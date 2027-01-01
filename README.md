# One interlacer for every equal-cap slice

Alexander Carpenter, 29 December 2026

[**One Interlacer for Every Equal-Cap Slice**](one-interlacer.pdf) (25 pages) proves the statement for every $n\ge3$.
[**A Second Proof for $n\ge101$**](second-proof.pdf) (27 pages) proves the case of large $n$ again.
Project page: <https://goodcarp.github.io/equal-cap-interlacer/>

Let $H_{r,k}$ be the numerator of the Ehrhart series of $\lbrace x\in[0,r]^n:\sum x_i=k\rbrace$, and let

```math
x_{n,j}=\left(\frac{\sin(j\pi/n)}{\sin((j+\frac12)\pi/n)}\right)^{2n}\qquad(1\le j\le n-2).
```

For every $n\ge3$, every $r\ge1$ and every $k$ with $n\le k\le rn-n$, the points $-x_{n,j}$ cut the negative axis into $n-1$ intervals, and $H_{r,k}$ has exactly one zero in each. So one explicit polynomial interlaces the whole two-parameter family, and every nonzero combination of its members with nonnegative coefficients has only real, simple zeros.

The theorem does not cover unequal caps, nor the levels $k<n$ and $k>rn-n$, where the slice has no interior lattice point. The hypersimplices are among those. So the real-rootedness that Ferroni and McGinnis conjectured for slices of boxes stays open in general.

## What was known

Ferroni and McGinnis conjectured that slices of boxes have real-rooted $h^\ast$-polynomials, and an interlacing property when one cap is split. W. Jiang proved the second up to level five and found that it fails at level six; a second construction is due to ProgramComputer. If $r\ge k$ the slice is a dilated simplex and real-rootedness is a theorem of Jochemko. At the middle level it follows from work of Ohsugi, Tsuchiya and Konoike. For $r=1$ see [doi:10.5281/zenodo.25316815](https://doi.org/10.5281/zenodo.25316815). For equal caps in at most 18 coordinates there is a proof by kter1, checked in Lean. Zuo and Luo treat all caps when $n$ is large compared with $k$.

Added 31 December 2026: on 30 December, after the paper was finished, [InfinitySpeed](https://github.com/InfinitySpeed/mathematical-results/tree/main/combinatorics/algebraic-combinatorics/prism-slice-ehrhart-roots) posted a computer-assisted proof of real-rootedness for all caps, equal or not, at levels 7 to 13 and their reflections. We have not checked it. The paper does not cite it yet.

A common interlacer for all slices that are wide enough can be read off from a paper of Nill, and one for all caps at fixed small $k$ and large $n$ from a report of Alexandersson. Neither states it; the inference is ours. New here are an explicit polynomial and a range with no condition on the width. We did not find the theorem stated elsewhere. The paper gives each source.

## What is proved, and how it is checked

| Part | How | What it does not cover |
|---|---|---|
| Every $n\ge101$ | Written proof (Sections 5 to 15). `verify.py` certifies the numerical inequalities marked in the text, 3,967 checks in ball arithmetic. `tests.py` compares the lemmas with values obtained in other ways | Not formalized. The tests are not part of the proof |
| Every $n\ge101$, again | Written proof in `second-proof.pdf`, with other estimates. Programs I to IV make its numerical comparisons in ball arithmetic | Not formalized. It has the same outline as the first proof, with the same reduction and the same exact formula |
| $3\le n\le100$: infinitely many slices reduce to finitely many inequalities | Written proof (Lemma 3). `validate.py` compares the formulas of both programs with direct counts of lattice points | Not formalized |
| $3\le n\le100$: the 980,920,465 inequalities | `certificate.py` and `second_certificate.py`, in ball arithmetic with the Arb library. `third/certificate3.py`, which decides every inequality in whole numbers, with its own proved bounds for $\pi$ and the sine and no numerical library; it counts 981,248,716, because it treats $k\le r$ as a case of its own | All three use the same reduction, so they check the arithmetic and not the reduction |

No human specialist has refereed any of this.

**Where to press.** Proposition 15, page 13: the exact formula, which both proofs for $n\ge101$ use. Lemma 25, page 19: the inequality for the exponents. Lemma 3, page 4: the reduction for $n\le100$.

## Files

| File | |
|---|---|
| [`one-interlacer.pdf`](one-interlacer.pdf) | the paper, for every $n\ge3$ |
| [`second-proof.pdf`](second-proof.pdf) | a second proof for $n\ge101$ |
| `source/` | LaTeX sources, and the program that draws the figure |
| `large-n/verify.py`, `verify.log` | the numerical inequalities of Sections 5 to 14 |
| `large-n/tests.py`, `tests.log` | tests of the lemmas, with controls that must fail |
| `second-proof/program_I.py` to `program_IV.py` | the numerical part of the second proof, with logs |
| `second-proof/program_V.py`, `test_planted.py` | controls and a test, not part of the proof |
| `certificate/certificate.py` | the certificate for $3\le n\le100$ |
| `certificate/second_certificate.py` | the second certificate, by another formula |
| `certificate/validate.py` | tests the reduction |
| `certificate/run-*.txt` | the two complete runs, 3 to 100 |
| [`certificate/third/`](certificate/third/README.md) | the third certificate for $3\le n\le100$, in whole numbers: its reduction with all bounds, the programs, tests, controls and logs |
| `SHA256SUMS.txt` | hashes of all files |

```sh
python3 large-n/verify.py
python3 large-n/tests.py
bash second-proof/run_all.sh
python3 certificate/validate.py 10 30
python3 certificate/certificate.py 3 30
python3 certificate/second_certificate.py 3 30

cd certificate/third
rustc --edition 2021 -O -C target-cpu=native -o kernel/kernel kernel/kernel.rs
python3 -B certificate3.py 3 30
python3 -B check_log.py
```

The programs need python-flint; `large-n/tests.py` also needs numpy and mpmath. The third certificate needs no package, only Python 3 and the Rust compiler. `verify.py` takes ten seconds and `large-n/tests.py` a few minutes. The complete range 3 to 100 takes a few hours on a laptop with each of the first two certificates, and about 21 minutes of processor time with the third.

## AI use

AI USE: The authors disclose extensive use of unreleased agentic software, TORMENT NEXUS (courtesy "Hell Labs"), with special thanks to OpenAI, Anthropic, and DeepMind for the use of their latest public models in the production of this research.

## Cite

```bibtex
@misc{carpenter2026interlacer,
  author = {Alexander Carpenter},
  title  = {One Interlacer for Every Equal-Cap Slice},
  year   = {2026},
  note   = {Preprint, 29 December 2026},
}
```

## License

Texts, figures and tables: [CC BY 4.0](LICENSE-CC-BY-4.0.md). Programs: [MIT](LICENSE).
