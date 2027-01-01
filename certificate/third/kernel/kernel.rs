// kernel.rs -- the long loop of certificate3: fixed-width exact integer arithmetic, no crates,
// no floating point in any decision (f64 only for the two diagnostic margins that are printed).
// Build:  rustc --edition 2021 -O -C target-cpu=native -o kernel/kernel kernel/kernel.rs
//
// It reads from stdin (little endian; numbers are  sign:i8, exp:i32, mant:3 x u64, value sign*mant*2^exp):
//   header:  n:u32  flags:u32 (bit 0: also compute the sum-of-|terms| margin)  y0:u64  z0:u64
//   table P: for j=1..n-2, for p=0..n-1: number.   true (-1)^j P_p(T_j) = sign*(mant+t)*2^exp, |t| <= 2
//   blocks:  ncols:u32 (0 = end), then for each column l, for p=0..n-1: number.
//                                                  true coefficient  = sign*(mant+t)*2^exp, 0 <= t < 1
// For every block it answers one line:  count failures log2_ratio rel_margin list-of-failures
//
// For a column l and a j:   c_p = coefficient * P_p(T_j),  p = 0..n-1.
//   product of mantissas  M = mA*mP < 2^384, |true - M| <= 2 mA + mP + 2 < 2^194  (units 2^(eA+eP));
//   tau = max_p (eA+eP) + 256 over the p with a nonzero coefficient, sh_p = tau - (eA+eP) >= 256;
//   chat_p = sign * floor(M / 2^sh_p), |chat_p| < 2^128, |c_p/2^tau - chat_p| < 1 + 2^-62 < 2 = rho.
// Then d_q = sum_p binom(p,q) c_p is 2^tau times (dhat_q + error), |error| < rho * binom(n,q+1),
// so  dhat_q > rho*binom(n,q+1)  proves d_q > 0.   |dhat_q| < 2^128 binom(n,q+1) < 2^253 for n <= 128:
// arithmetic modulo 2^256 in two's complement is therefore exact.

use std::io::{self, BufRead, Read, Write};

const W: usize = 4;
type Big = [u64; W];
const PRIME: u64 = (1 << 61) - 1;

#[derive(Clone, Copy)]
struct Num {
    s: i8,
    e: i32,
    m: [u64; 3],
}

#[inline(always)]
fn add(a: &Big, b: &Big) -> Big {
    let mut r = [0u64; W];
    let mut c = false;
    for i in 0..W {
        let (v, c1) = a[i].overflowing_add(b[i]);
        let (v, c2) = v.overflowing_add(c as u64);
        r[i] = v;
        c = c1 | c2;
    }
    r
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn add_assign(a: &mut Big, b: &Big) {
    use core::arch::x86_64::_addcarry_u64;
    #[allow(unused_unsafe)]
    unsafe {
        let mut c = 0u8;
        for i in 0..W {
            let mut v = 0u64;
            c = _addcarry_u64(c, a[i], b[i], &mut v);
            a[i] = v;
        }
    }
}
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
fn add_assign(a: &mut Big, b: &Big) {
    *a = add(a, b);
}

fn neg(a: &Big) -> Big {
    let mut r = [0u64; W];
    let mut c = true;
    for i in 0..W {
        let (v, c1) = (!a[i]).overflowing_add(c as u64);
        r[i] = v;
        c = c1;
    }
    r
}

fn is_neg(a: &Big) -> bool {
    a[W - 1] >> 63 == 1
}

/// a > b as signed numbers
#[inline(always)]
fn greater(a: &Big, b: &Big) -> bool {
    let (x, y) = (a[W - 1] as i64, b[W - 1] as i64);
    if x != y {
        return x > y;
    }
    for i in (0..W - 1).rev() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    false
}

fn mul3(a: &[u64; 3], b: &[u64; 3]) -> [u64; 6] {
    let mut r = [0u64; 6];
    for i in 0..3 {
        let mut c = 0u128;
        for k in 0..3 {
            let t = (a[i] as u128) * (b[k] as u128) + r[i + k] as u128 + c;
            r[i + k] = t as u64;
            c = t >> 64;
        }
        r[i + 3] = c as u64;
    }
    r
}

/// floor(m / 2^sh) for sh >= 256; the result is < 2^128
fn shr(m: &[u64; 6], sh: i64) -> Big {
    assert!(sh >= 256);
    let mut r = [0u64; W];
    if sh >= 384 {
        return r;
    }
    let (w, b) = ((sh / 64) as usize, (sh % 64) as u32);
    for i in w..6 {
        let mut v = m[i] >> b;
        if b > 0 && i + 1 < 6 {
            v |= m[i + 1] << (64 - b);
        }
        r[i - w] = v;
    }
    r
}

// ---- residues modulo 2^61 - 1 for the independent checks
fn mm(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % PRIME as u128) as u64
}
fn residue(limbs: &[u64]) -> u64 {
    // 2^64 = 8 mod PRIME
    let mut r = 0u64;
    for &x in limbs.iter().rev() {
        r = ((r as u128 * 8 + x as u128) % PRIME as u128) as u64;
    }
    r
}
fn residue_signed(a: &Big, two256: u64) -> u64 {
    let r = residue(a);
    if is_neg(a) {
        (r + PRIME - two256) % PRIME
    } else {
        r
    }
}

fn to_f64(a: &Big) -> f64 {
    let ng = is_neg(a);
    let b = if ng { neg(a) } else { *a };
    let mut v = 0f64;
    for i in (0..W).rev() {
        v = v * 18446744073709551616.0 + b[i] as f64;
    }
    if ng {
        -v
    } else {
        v
    }
}

fn read_exact(inp: &mut impl Read, n: usize) -> Vec<u8> {
    let mut b = vec![0u8; n];
    inp.read_exact(&mut b).expect("short input");
    b
}
fn u32_of(b: &[u8]) -> u32 {
    u32::from_le_bytes(b[..4].try_into().unwrap())
}
fn u64_of(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}
fn numbers(inp: &mut impl Read, k: usize) -> Vec<Num> {
    let b = read_exact(inp, 29 * k);
    b.chunks(29)
        .map(|c| {
            let s = c[0] as i8;
            assert!(s >= -1 && s <= 1);
            let m = [u64_of(&c[5..]), u64_of(&c[13..]), u64_of(&c[21..])];
            assert!(s != 0 || m == [0; 3]);
            Num { s, e: u32_of(&c[1..]) as i32, m }
        })
        .collect()
}

fn main() {
    let stdin = io::stdin();
    let mut inp = io::BufReader::with_capacity(1 << 20, stdin.lock());
    let out = io::stdout();
    let mut out = out.lock();
    let h = read_exact(&mut inp, 24);
    let n = u32_of(&h) as usize;
    let flags = u32_of(&h[4..]);
    let (y0, z0) = (u64_of(&h[8..]) % PRIME, u64_of(&h[16..]) % PRIME);
    assert!(n >= 3 && n <= 128);
    let pt = numbers(&mut inp, (n - 2) * n);

    // thresholds rho * binom(n, q+1), rho = 2, by Pascal's triangle
    let mut row: Vec<Big> = vec![[0; W]; n + 1];
    row[0] = [2, 0, 0, 0];
    for _ in 0..n {
        for q in (1..=n).rev() {
            row[q] = add(&row[q], &row[q - 1]);
        }
    }
    let thr: Vec<Big> = row[1..].to_vec();
    let thrf: Vec<f64> = thr.iter().map(to_f64).collect();

    let two256 = {
        let mut r = 1u64;
        for _ in 0..W {
            r = mm(r, 8);
        }
        r
    };
    let mut ypow = vec![1u64; n]; // y0^q
    let mut opow = vec![1u64; n]; // (1+y0)^p
    for q in 1..n {
        ypow[q] = mm(ypow[q - 1], y0);
        opow[q] = mm(opow[q - 1], (1 + y0) % PRIME);
    }
    let _ = z0;

    let mut c: Vec<Big> = vec![[0; W]; n];
    let mut d: Vec<Big> = vec![[0; W]; n];
    let mut ca: Vec<Big> = vec![[0; W]; n];
    let mut da: Vec<Big> = vec![[0; W]; n];
    loop {
        let ncols = u32_of(&read_exact(&mut inp, 4)) as usize;
        if ncols == 0 {
            break;
        }
        let cf = numbers(&mut inp, ncols * n);
        let (mut count, mut bad) = (0u64, 0u64);
        let (mut ratio, mut rel) = (f64::INFINITY, f64::INFINITY);
        let mut where_ = String::new();
        for l in 0..ncols {
            let col = &cf[l * n..(l + 1) * n];
            for j in 1..n - 1 {
                let pv = &pt[(j - 1) * n..j * n];
                let mut top = i64::MIN;
                for p in 0..n {
                    if col[p].s != 0 {
                        top = top.max(col[p].e as i64 + pv[p].e as i64);
                    }
                }
                if top == i64::MIN {
                    top = 0; // the whole column is zero (only in controls): d = 0, counted as failure
                }
                let tau = top + 256;
                let mut want = 0u64;
                for p in 0..n {
                    // stored by descending p
                    let sg = col[p].s * pv[p].s;
                    let v = if col[p].s == 0 {
                        [0; W]
                    } else {
                        let m = mul3(&col[p].m, &pv[p].m);
                        // check of the product modulo 2^61-1
                        assert!(residue(&m) == mm(residue(&col[p].m), residue(&pv[p].m)), "product check");
                        shr(&m, tau - (col[p].e as i64 + pv[p].e as i64))
                    };
                    let v = if sg < 0 { neg(&v) } else { v };
                    c[n - 1 - p] = v;
                    want = (want + mm(residue_signed(&v, two256), opow[p])) % PRIME;
                }
                if flags & 1 == 1 {
                    for p in 0..n {
                        ca[p] = if is_neg(&c[p]) { neg(&c[p]) } else { c[p] };
                    }
                    shift(&mut ca, &mut da, n);
                }
                shift(&mut c, &mut d, n);
                let mut got = 0u64;
                for q in 0..n {
                    got = (got + mm(residue_signed(&d[q], two256), ypow[q])) % PRIME;
                    count += 1;
                    if !greater(&d[q], &thr[q]) {
                        bad += 1;
                        if bad <= 200 {
                            // N: proved negative, U: undecided
                            let k = if greater(&neg(&d[q]), &thr[q]) { 'N' } else { 'U' };
                            where_.push_str(&format!(" {}:{}:{}:{}", j, l, q, k));
                        }
                    }
                    let f = to_f64(&d[q]);
                    ratio = ratio.min(f / thrf[q]);
                    if flags & 1 == 1 {
                        rel = rel.min(f / to_f64(&da[q]));
                    }
                }
                assert!(got == want, "shift check");
            }
        }
        writeln!(out, "{} {} {:e} {:e}{}", count, bad, ratio, rel, where_).unwrap();
        out.flush().unwrap();
    }
    let mut rest = String::new();
    let _ = inp.read_line(&mut rest);
}

/// c = [c_N, ..., c_0] (destroyed) -> d with sum c_p (1+y)^p = sum d_q y^q, additions only
#[inline(never)]
fn shift(c: &mut [Big], d: &mut [Big], n: usize) {
    for q in 0..n {
        let len = n - q;
        let mut acc = c[0];
        for x in c[1..len].iter_mut() {
            add_assign(&mut acc, x);
            *x = acc;
        }
        d[q] = acc;
    }
}
