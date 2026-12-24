# Thirty curves, rerun as a known set

The 30 equations of the [held-out test](../../heldout/open34/README.md), searched again after Adynatos gained a search for quadratic identities. **This is not a held-out test.** The search implements the argument that Bogdan Grechuk and Eugene Go use for 25 of these equations, and it was written after reading their proofs. The run measures what the search finds from each equation alone, at a budget fixed before any search ran on them.

The [held-out run](../../heldout/open34/README.md#results) stays as published: Adynatos at `64bae31` proved none of the 30.

## What was known before the run

- **The method.** The [quadratic identity search](https://github.com/Porismo/Adynatos/blob/64abc686281720f9efd6de20be55718f874e6751/docs/reference.md#quadratic-identities-on-cubic-curves) finds an identity $HT=U^2+dV^2$ that holds on the curve, as in Proposition 2 of [arXiv:2610.18916](https://arxiv.org/abs/2610.18916). Before writing it, we recomputed the paper's 26 identities for 22 of the equations and compiled Lean proofs from the 14 that a single identity with coprime $U$ and $V$ settles.
- **The design.** The paper's identities shaped the limits of the search: $H$ linear in $y$ or quadratic and semidefinite, $d$ squarefree with primes up to 13, residue moduli up to 64 and 81, swept primes up to 400. Every $d$ in the paper's identities lies in that range.
- **The budget.** At most 150,000 candidates $H$ per equation, set before any search ran on these equations.
- **Dry runs.** Before this run, the search alone ran on the 30 equations and on their 30 controls, and the proofs it emitted were compiled in Lean.
- **A stopped start.** A first start of this run, at [`44c0f66`](https://github.com/Porismo/Adynatos/commit/44c0f663e519c3380b4fa1b941ca19edb0515b99), was stopped during its first step. We had found that the search skipped every quadratic $H$ whose discriminant is a constant times a square. Such an $H$ cannot serve the one $d$ in the square class of its discriminant, but it can serve every other $d$. We found this fault by asking why the search missed `r6c3`, whose identity in the paper has this form, so this known set prompted the fix. [`64abc68`](https://github.com/Porismo/Adynatos/commit/64abc686281720f9efd6de20be55718f874e6751) keeps those $H$. Both dry runs were then repeated: the search found certificates for 15 of the 30 equations and none of the controls, and all 15 proofs compiled.

## Protocol

- **Claims and controls.** The held-out test's [`cases.json`](../../heldout/open34/cases.json) and the 30 controls that its [`check.py`](../../heldout/open34/check.py) writes, unchanged.
- **Engine.** Adynatos at [`64abc68`](https://github.com/Porismo/Adynatos/commit/64abc686281720f9efd6de20be55718f874e6751) with its defaults: three rounds and no supplied facts. The quadratic identity search tries at most 150,000 candidates per equation.
- **Commands.** The four commands of the [held-out protocol](../../heldout/open34/README.md#commands), unchanged, run once from a clean checkout of Adynatos with absolute paths in place of `..`.

## Results

**Adynatos proved 15 of the 30 equations.** Every proof came from the quadratic identity search, and Lean and Nanoda accepted all 15. [`manifest.py verify`](run/logs/verify.log) bound each proof to its declaration. Adynatos proved none of the 30 controls, as the protocol requires.

The run took place once, on 24 December 2026 from 16:39 to 18:46 UTC. Adynatos was at [`64abc68`](https://github.com/Porismo/Adynatos/commit/64abc686281720f9efd6de20be55718f874e6751) with no local changes, and this repository was at [`32e785f`](https://github.com/Porismo/Adynatos-research/commit/32e785f7167b25cb635c9864c2443b3fe49ea8a0). It used the same Apple-silicon Mac with 10 cores as the held-out run, running Lean 4.37.0 and Python 3.15.2 ([`environment.json`](run/checks/environment.json)). Other work shared the machine, with a load average near 300, so these times do not compare with the held-out run's. The controls and the baseline results match the held-out run's byte for byte.

| Step | Time | Result |
|---|---:|---|
| Checks | 137 s | Transcription confirmed, 30 control witnesses checked by Lean, each baseline 0 of 30 |
| Search | 3313 s | 15 proved, 15 `UNKNOWN` |
| Verify | 143 s | Exit 0: the 15 proofs match the declarations |
| Controls | 4020 s | 0 proved, 30 `UNKNOWN` |

| Table 1 | Equation | Adynatos | $H$ | $d$ | Candidates | As in the paper | Control |
|---|---|---|---|---:|---:|---|---|
| `r1c1` | `y^3-y=x^4+2*x-2` | **PROVED** | `y^2-2*x*y-2*y+4*x^2+3` | 1 | 13,840 | yes | UNKNOWN |
| `r2c1` | `y^3+y=x^4+x+4` | **PROVED** | `y^2+y+2*x^2+4*x+5` | 3 | 20,596 | yes | UNKNOWN |
| `r3c1` | `y^3+x*y=x^4+4` | **PROVED** | `y^2+y+x^2-x+2` | 3 | 509 | no | UNKNOWN |
| `r4c1` | `y^3+x*y=x^4+x+2` | UNKNOWN | — | | | | UNKNOWN |
| `r5c1` | `y^3+y^2+x*y=x^4+1` | UNKNOWN | — | | | | UNKNOWN |
| `r6c1` | `y^3+x*y=x^4+x+3` | UNKNOWN | — | | | | UNKNOWN |
| `r7c1` | `y^3+x*y=x^4-x-3` | **PROVED** | `2*y+x^2+4*x+1` | -3 | 1,552 | yes | UNKNOWN |
| `r8c1` | `y^3+x*y=x^4+x-3` | **PROVED** | `y^2+2*x*y+2*x^2-2*x+4` | 2 | 8,811 | no | UNKNOWN |
| `r9c1` | `y^3+x*y+y=x^4-x+1` | **PROVED** | `2*y^2+x^2+2` | 2 | 277 | no | UNKNOWN |
| `r10c1` | `y^3+y^2=x^4+x+4` | **PROVED** | `y+2*x+3` | 7 | 345 | yes | UNKNOWN |
| `r1c2` | `y^3-y^2=x^4+2*x+2` | **PROVED** | `2*y+x^2-2*x-3` | -2 | 1,541 | yes | UNKNOWN |
| `r2c2` | `y^3+y^2=x^4+2*x-2` | **PROVED** | `2*y-x^2+2*x-1` | -6 | 411 | yes | UNKNOWN |
| `r3c2` | `y^3-y^2+x*y=x^4+2` | **PROVED** | `y^2+x*y+y+x^2+1` | -5 | 259 | no | UNKNOWN |
| `r4c2` | `y^3+y=x^4+x+6` | UNKNOWN | — | | | | UNKNOWN |
| `r5c2` | `y^3+y=x^4+x-6` | **PROVED** | `y^2-y+2*x^2-2*x+5` | 3 | 8,722 | no | UNKNOWN |
| `r6c2` | `y^3+2*y=x^4+x+4` | UNKNOWN | — | | | | UNKNOWN |
| `r7c2` | `y^3+y=x^4+2*x+4` | **PROVED** | `y-2*x+2` | -2 | 137 | yes | UNKNOWN |
| `r8c2` | `y^3+y=x^4+2*x-4` | UNKNOWN | — | | | | UNKNOWN |
| `r9c2` | `y^3+x*y+y=x^4+4` | UNKNOWN | — | | | | UNKNOWN |
| `r10c2` | `y^3+x*y-y=x^4+4` | UNKNOWN | — | | | | UNKNOWN |
| `r1c3` | `y^3+x*y-y=x^4-4` | UNKNOWN | — | | | | UNKNOWN |
| `r2c3` | `y^3+x*y=x^4+x+4` | UNKNOWN | — | | | | UNKNOWN |
| `r3c3` | `y^3+x*y=x^4-x-4` | **PROVED** | `y^2+x*y-2*y+x^2+4` | 3 | 3,204 | yes | UNKNOWN |
| `r4c3` | `y^3+x*y=x^4+x^2+2` | UNKNOWN | — | | | | UNKNOWN |
| `r5c3` | `y^3-y^2+y=x^4+x+2` | UNKNOWN | — | | | | UNKNOWN |
| `r6c3` | `y^3+y^2+y=x^4+x+2` | **PROVED** | `y^2-x*y+2*x^2+7*x+7` | -21 | 122,644 | yes | UNKNOWN |
| `r7c3` | `y^3+y^2-y=x^4+x+2` | UNKNOWN | — | | | | UNKNOWN |
| `r8c3` | `y^3+x*y-y=x^4+x+2` | UNKNOWN | — | | | | UNKNOWN |
| `r9c3` | `y^3-y=x^4-x^2+x+2` | UNKNOWN | — | | | | UNKNOWN |
| `r10c3` | `y^3-y=x^4-x^2+x-2` | **PROVED** | `2*y-x^2-x+3` | -5 | 786 | yes | UNKNOWN |

$H$ is the identity the search found, and Candidates counts the $H$ it tried, this one included. The column before the last says whether the paper uses the same $H$, up to sign. The last column is the search on the shifted equation, which has a solution and must stay unproved.

### What the outputs hold

- [`run/checks`](run/checks/) holds the 30 controls, the baseline results and the environment.
- [`run/proofs`](run/proofs/) holds the search: its inputs, the Lean it generated, `search.log`, `audit.json`, the export `proof.ndjson.gz` and the Nanoda log, with a `SHA256SUMS` manifest. The plan behind each proof is in `audit.json` under `results`. Rendering the proofs as terms failed, as `term_rendering.log` shows, so Lean and Nanoda checked the tactic replay, as the engine does in that case.
- [`run/controls`](run/controls/) holds the same for the controls.
- [`run/logs`](run/logs/) holds each command's output. `run.log` holds the start time and exit code of each step, and `stopped.log` holds the same for the stopped start.

## What it shows

The quadratic identity search finds a proof for 15 of the 30 equations from the equation alone, where the held-out run found none. For 10 of them it finds the paper's identity, up to sign. For the other 5 it finds a different identity earlier in its order. For `r3c1` and `r8c1` the paper's identities leave $U$ and $V$ with a common factor, which this search does not handle.

Of the 25 equations that the paper settles with quadratic identities, 10 remain open to the search:

- `r4c2` needs one identity, and the paper's passes every check of the search. It is candidate 399,738 in the search order, past the budget of 150,000.
- `r5c1` and `r7c3` need one identity, and the paper's passes every check but the sign. The search proves $H>0$ only from $H\ge0$ or $T\ge0$ at every integer point, and neither holds here.
- `r6c1`, `r2c3`, `r4c3` and `r9c3` need two identities: the paper combines two for each.
- `r4c1` needs Proposition 9 of the paper, whose $d$ depends on $x$.
- `r6c2` and `r8c2` are the two equations that the paper settles together.

The other 5 equations, `r9c2`, `r10c2`, `r1c3`, `r5c3` and `r8c3`, need cubic reciprocity, which is outside this search.

This run measures a method on the problems that shaped it, so it does not show how the search would do on curves it has not seen. It shows that the argument can now be found and checked without help: each of the 15 proofs starts from the equation alone and passes both checkers.
