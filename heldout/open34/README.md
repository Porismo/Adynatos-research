# Thirty open curves

A held-out test of Adynatos, frozen before any run. Each of the 30 equations below was open until 2026: no known method could decide whether it has an integer solution. They are Table 1 of Bogdan Grechuk and Eugene Go, [Certifying non-existence of integer points on curves](https://arxiv.org/abs/2610.18916) (arXiv:2610.18916v1, 12 October 2026). The table lists the two-variable equations of size at most 34 for which that question was open. The paper proves that none of them has an integer solution, and its proofs are formalized in Lean.

None of these equations guided the development of Adynatos, and none had been given to it before this protocol was committed.

## Protocol

- **Claims.** [`cases.json`](cases.json) declares each equation over the integers, with the goal that it has no solution. Each key gives the equation's place in Table 1: `r3c2` is row 3, column 2.
- **Transcription.** Two independent reads of the paper's HTML gave the same 30 equations. [`check.py`](check.py) recomputes each equation's size, $h(P)=\sum_i \lvert a_i\rvert 2^{d_i}$, and finds the paper's counts: 4 of size 32, 5 of size 33 and 21 of size 34. It also confirms that no equation has an integer solution with $\lvert x\rvert\le5000$.
- **Engine.** Adynatos at [`64bae31`](https://github.com/Porismo/Adynatos/commit/64bae31489fcd4b2dfae9e50d8862ff13e0fbfbf), the commit this repository pins, with its defaults: three rounds and no supplied facts.
- **Controls.** For each equation, the same polynomial with its constant term shifted so that $x=y=1$ solves it. Lean checks the 30 witnesses. Adynatos must prove none of them.
- **Baselines.** Lean's `grind`, `grind +suggestions` and `aesop`, each on exactly the compiled statements.
- **One run.** The run happens once, with the commands below, on one machine. Nothing in the engine, the inputs or this protocol changes between this commit and the results. The outputs are committed as produced, and every equation's result is published, proved or not.

## Commands

From a checkout of Adynatos at `64bae31` inside this repository, with its toolchain, as in the [main README](../../README.md#check-the-proofs):

```sh
cd adynatos
run=$(mktemp -d)
lake env python3 -BS ../heldout/open34/check.py . "$run/checks"
lake env python3 -BS manifest.py manifest ../heldout/open34/cases.json --batch --out "$run/proofs"
lake env python3 -BS manifest.py verify ../heldout/open34/cases.json --batch --out "$run/proofs"
lake env python3 -BS manifest.py manifest "$run/checks/controls.json" --batch --out "$run/controls"
```

The first command writes the controls and the baseline results. The second searches all 30 equations, and the third checks its proofs against the declarations. The last searches the controls.

## Results

**Adynatos proved none of the 30 equations.** Every search ended `UNKNOWN`: no proof within three rounds. `grind`, `grind +suggestions` and `aesop` proved none either. Adynatos proved none of the 30 controls, as the protocol requires.

The run took place once, on 24 December 2026 from 12:57 to 13:29 UTC. Adynatos was at `64bae31` with no local changes, and this repository was at [`0c6b67d`](https://github.com/Porismo/Adynatos-research/commit/0c6b67d), the commit that froze the test. The machine was an Apple-silicon Mac with 10 cores, running Lean 4.37.0 and Python 3.15.2 ([`environment.json`](run/checks/environment.json)). The commands were the four above, run from a separate checkout with absolute paths in place of `..`. The outputs went to one fixed folder rather than `mktemp -d`, and [`run/`](run/) holds them as produced.

| Step | Time | Result |
|---|---:|---|
| Checks | 119 s | Transcription confirmed, 30 control witnesses checked by Lean, each baseline 0 of 30 |
| Search | 601 s | 0 proved, 30 `UNKNOWN` |
| Verify | 3 s | Exit 2, `no matching proof roots`: there was no proof to check |
| Controls | 1191 s | 0 proved, 30 `UNKNOWN` |

| Table 1 | Equation | Size | Adynatos | `grind` | `grind +suggestions` | `aesop` | Control |
|---|---|---:|---|---|---|---|---|
| `r1c1` | `y^3-y=x^4+2*x-2` | 32 | UNKNOWN | — | — | — | UNKNOWN |
| `r2c1` | `y^3+y=x^4+x+4` | 32 | UNKNOWN | — | — | — | UNKNOWN |
| `r3c1` | `y^3+x*y=x^4+4` | 32 | UNKNOWN | — | — | — | UNKNOWN |
| `r4c1` | `y^3+x*y=x^4+x+2` | 32 | UNKNOWN | — | — | — | UNKNOWN |
| `r5c1` | `y^3+y^2+x*y=x^4+1` | 33 | UNKNOWN | — | — | — | UNKNOWN |
| `r6c1` | `y^3+x*y=x^4+x+3` | 33 | UNKNOWN | — | — | — | UNKNOWN |
| `r7c1` | `y^3+x*y=x^4-x-3` | 33 | UNKNOWN | — | — | — | UNKNOWN |
| `r8c1` | `y^3+x*y=x^4+x-3` | 33 | UNKNOWN | — | — | — | UNKNOWN |
| `r9c1` | `y^3+x*y+y=x^4-x+1` | 33 | UNKNOWN | — | — | — | UNKNOWN |
| `r10c1` | `y^3+y^2=x^4+x+4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r1c2` | `y^3-y^2=x^4+2*x+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r2c2` | `y^3+y^2=x^4+2*x-2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r3c2` | `y^3-y^2+x*y=x^4+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r4c2` | `y^3+y=x^4+x+6` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r5c2` | `y^3+y=x^4+x-6` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r6c2` | `y^3+2*y=x^4+x+4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r7c2` | `y^3+y=x^4+2*x+4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r8c2` | `y^3+y=x^4+2*x-4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r9c2` | `y^3+x*y+y=x^4+4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r10c2` | `y^3+x*y-y=x^4+4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r1c3` | `y^3+x*y-y=x^4-4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r2c3` | `y^3+x*y=x^4+x+4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r3c3` | `y^3+x*y=x^4-x-4` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r4c3` | `y^3+x*y=x^4+x^2+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r5c3` | `y^3-y^2+y=x^4+x+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r6c3` | `y^3+y^2+y=x^4+x+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r7c3` | `y^3+y^2-y=x^4+x+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r8c3` | `y^3+x*y-y=x^4+x+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r9c3` | `y^3-y=x^4-x^2+x+2` | 34 | UNKNOWN | — | — | — | UNKNOWN |
| `r10c3` | `y^3-y=x^4-x^2+x-2` | 34 | UNKNOWN | — | — | — | UNKNOWN |

A dash means the tactic did not prove the statement. The last column is the search on the shifted equation, which has a solution and must stay unproved.

### What the outputs hold

- [`run/checks`](run/checks/) holds the 30 controls, the baseline results and the environment.
- [`run/proofs`](run/proofs/) holds the search: its inputs, the Lean it generated, `search.log` and `audit.json`, with a `SHA256SUMS` manifest.
- [`run/controls`](run/controls/) holds the same for the controls.
- [`run/logs`](run/logs/) holds each command's output, and `run.log` holds the start time and exit code of each step.

### What it shows

Adynatos at `64bae31` finds no argument for these curves. The paper settles 25 of them with quadratic identities and 5 with cubic reciprocity. The default search, three rounds with no supplied facts, proved none of them, and neither did the three baselines.

The test is now spent. These equations are known to the project from here on, so a later run on them measures progress on a known set, not on held-out problems. Any such run is reported apart from this one, which stays as published.
