# Third certificate for $3\le n\le100$, in whole numbers

## What it proves

Take the slice of the cube $[0,r]^n$ where the coordinates add up to $k$. Count the lattice points in its multiples $m=0,1,2,\dots$ and write the generating function of these counts as $H_{r,k}(t)/(1-t)^n$. Let

```math
x_{n,j}=\left(\frac{\sin(j\pi/n)}{\sin((j+\frac12)\pi/n)}\right)^{2n}\qquad(1\le j\le n-2).
```

**Statement C(n).** For all integers $r\ge1$ and $n\le k\le rn-n$ and all $1\le j\le n-2$, the number $(-1)^jH_{r,k}(-x_{n,j})$ is positive.

So the points $-x_{n,j}$ separate the zeros of $H_{r,k}$, for all these $r$ and $k$ at once.

This folder proves C(n) for every $n$ from 3 to 100. The proof has two parts. `REDUCTION.md` shows on paper that C(n) follows from

```math
(n-2)\left(n+\left\lfloor\tfrac{n-1}2\right\rfloor n^2\right)
```

inequalities between explicit numbers. The program checks each of them: 981,248,716 in all, and none fails. Nothing is claimed here for $n>100$.

Every inequality is decided in whole numbers. The numbers $\pi$, $\sin$ and $x_{n,j}$ are enclosed between fractions, with bounds that `REDUCTION.md` proves. No numerical library is used.

## Files

| File | |
|---|---|
| `REDUCTION.md` | the reduction with all cases, and the proof of every error bound |
| `certificate3.py` | enclosures, exact coefficients, and the whole check in Python integers (`--exact`) |
| `kernel/kernel.rs` | the long loop with integers of 256 bits; its bounds stand in its first lines |
| `longrun.sh`, `run.log` | the complete run, $n=3$ to 100 |
| `check_log.py` | reads a log: every $n$ there, every count right, no failure, every least quotient of value and error bound above 1 |
| `tests.py`, `tests.log` | formulas against direct counts of lattice points; sines proved a second time; both routes compared |
| `tests_more.py`, `tests_more.log` | the points, the error radii, the bound $k\ge n$, the integers that the kernel judges, and the comparison in both routes |
| `tests_more_planted.log` | seven planted faults, each noticed by `tests_more.py` |
| `exact.log` | $n=50$ and $n=100$ with the Python route alone, without the Rust program |
| `controls.py`, `controls.log` | wrong statements and wrong computations that must be refused |

## How to run

You need Python 3 and the Rust compiler `rustc`, and no package.

```sh
rustc --edition 2021 -O -C target-cpu=native -o kernel/kernel kernel/kernel.rs
python3 -B check_log.py                       # is run.log complete and without failure?
python3 -B certificate3.py 3 30               # a part of the run, a few seconds, printed only
python3 -B certificate3.py --exact 3 20       # the same without the Rust program
python3 -B tests.py                           # about 4 minutes
python3 -B tests_more.py                      # about 14 minutes
python3 -B tests_more.py planted              # about 2 minutes
python3 -B controls.py                        # about 1 minute
python3 -B certificate3.py 3 100 again.log    # the whole range, about 21 minutes of processor time
python3 -B check_log.py again.log
```

`longrun.sh` writes into `run.log` and skips every $n$ that is already there. To repeat the run with it, move `run.log` away first. `certificate3.py` ends with exit code 0 also when an inequality fails, so use `check_log.py`, which ends with 1 in that case.

A line of the log gives the number of inequalities, the failures, the least quotient of a value and its error bound, the least quotient of a value and the sum of its terms without signs, the binary places of the table of values, and the seconds. The least quotient of value and error bound in the whole run is $5.38\cdot10^{11}$, at $n=100$. These quotients are printed from floating point. No decision of the program uses them. `check_log.py` reads the first one as a cross check.

## What one has to trust

- `REDUCTION.md`, which is a proof on paper.
- Python's integers, the Rust compiler and the machine.
- The programs, where they do not check themselves. During a run they check, modulo the prime $2^{61}-1$, the coefficients of the forms, every product and every shifted polynomial, and they check the number of inequalities. They stop if a check fails. These checks do **not** cover the coefficients of the polynomials $F_i$, the coordinates of the cells and the binomials (they stand on both sides of the check), the powers $n^p$, the table of the values $P_p(T_j)$ with their radii, the shift to a common unit, the thresholds and the comparison. For these there are `tests.py` and `tests_more.py`, and reading.

The tests are comparisons, not part of the proof. The Python route without the Rust program was run for $n=3$ to 32 (`tests.log`) and for $n=50$ and 100 (`exact.log`), with the same counts and no failure. So the largest $n$ does not rest on the Rust program. For $n=100$ it takes about 25 minutes of processor time.

## Controls

- $\frac14$ or $\frac34$ in place of $\frac12$ in $x_{n,j}$ is refused for $n=4$ to 16. For $n=3$, where there is only one point, both are accepted.
- $k\ge\lceil n/2\rceil$ in place of $k\ge n$ is refused for $n=3$ to 16.
- $k\ge n-1$ is refused for $n=3,4,5$ only. For $n=6$ to 16 the inequalities hold for it as well, so this change is no control there.
- A term of the inclusion and exclusion left out is always caught by the check of the coefficients and by a direct count. The signs alone do not always show it: without the terms $i=1$ or $i=3$ they stay right for $n\le16$.
- One coefficient changed by 1 is caught in each trial, one for every $n$ from 3 to 16.
- Seven faults that do not disturb the program, and that `tests.py` does not notice, are noticed by `tests_more.py`: an error radius set to 0; $k\ge n+1$ in place of $k\ge n$; a threshold of 0; the last inequality of each group counted but not judged; a wrong carry in a shift; the exponent $2n-1$ in place of $2n$; in the Python route, a value accepted when it is above 0 and not above its error bound. Three of them ($k\ge n+1$, the last inequality not judged, the exponent $2n-1$) are noticed by `controls.py` as well.

## What it shares with the two other programs

`certificate.py` and `second_certificate.py`, one folder up, prove the same statement in ball arithmetic with the library Arb.

**Shared: the reduction.** All three use the same points, the same formula of inclusion and exclusion, the reflection $k\mapsto rn-k$, the same cells between consecutive integers of $k/r$, and the same expansion in two variables. For $k\ge r$ the inequalities are the same ones up to positive factors. The case $k\le r$ is a case of its own here and gives $n(n-2)$ further inequalities for each $n$, together $328{,}251=981{,}248{,}716-980{,}920{,}465$. They repeat the ones at the edge $k=r$ of the first cell. So this is not a second reduction: a mistake in the idea of the reduction would hurt all three.

**Not shared: the arithmetic.** The programs have no code in common. This one finds the values of $H$ through the polynomials $P_p$ in $1/(1+x)$, has its own series for $\pi$ and the sine, makes the last step by additions only, and works with whole numbers and one proved error bound in place of balls. A mistake in Arb or in python-flint would not touch it.
