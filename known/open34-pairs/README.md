# Thirty curves, rerun with two more steps of the argument

The 30 equations of the [held-out test](../../heldout/open34/README.md), searched again after the quadratic identity search of Adynatos gained two more steps of the argument of Bogdan Grechuk and Eugene Go. The search can now prove $H>0$ through the curve, and it can combine two identities that each settle part of the solutions. **This is not a held-out test.** Both steps were written to settle equations of this set, chosen from the paper's proofs. The run measures what the search finds from each equation alone, at the budget of the [first known-set run](../open34/README.md).

The [held-out run](../../heldout/open34/README.md#results) and the [first known-set run](../open34/README.md#results) stay as published. Adynatos proved none of the 30 at `64bae31` and 15 at `64abc68`.

## What was known before the run

- **The first known-set run.** It proved 15 of the 30 equations, and [its account](../open34/README.md#what-it-shows) of the other 15 named what each one needs.
- **The targets.** The two steps were written for seven of those 15:
  - `r5c1` and `r7c3`, whose identities in the paper pass every check of the search but the sign;
  - `r6c1`, `r2c3`, `r4c3` and `r9c3`, which the paper settles with two identities each;
  - `r4c2`, whose identity in the paper lies past the budget. The plan was a faster screen or a better order, with the budget unchanged.

  `r4c1`, `r6c2`, `r8c2` and the five equations that need cubic reciprocity were left out.
- **The method.** The [quadratic identity search](https://github.com/Porismo/Adynatos/blob/a2b604097c2a7b9369cb5f5dba705486c6ccd9ab/docs/reference.md#quadratic-identities-on-cubic-curves) at `a2b6040` adds two steps.
  - *The sign through the curve.* For linear $H$, completing the square gives $4\alpha^2T=\kappa\big((2\alpha^2y+t(x))^2+G(x)\big)$. When $G$ is negative for some $x$, the proof cuts $x$ at two points. Beyond each cut, $G$ has nonnegative coefficients in the distance from the cut. For each $x$ between the cuts, the equation in $y$ has no root modulo some prime, so no integer point lies over $x$.
  - *Pairs of identities.* An identity settles a solution when the symbol is $-1$ at every prime of $2d$. When one of these primes gives $-1$ only for some residue classes of $H$, the identity settles only the solutions in those classes. If no single identity settles an equation within the budget, the search returns the first pair whose classes cover every solution modulo a power of that prime.
- **The design.** The new limits were set while working on these equations. The cuts lie within 64 of zero and at most 40 integers apart. Each $x$ between them gets a prime below 200, and a pair shares one prime. The limits of the first known-set run stay.
- **The budget.** At most 150,000 candidates $H$ per equation, as in the first known-set run.
- **Trial searches.** While writing the two steps, we ran the search on the seven targets. We also located the paper's identities for them in the search order.
- **Dry runs.** Before this run, the search alone ran on the 30 equations and on their 30 controls at the budget of 150,000. It settled 21 equations and none of the controls.
- **Changes after the dry runs began.** These changed how the engine writes Lean. They did not change which candidates the search tries or what it accepts.
  - Two steps that drew Lean warnings were rewritten.
  - The first proof written for `r2c3` checked residue classes modulo 64 and 81. It was still compiling after nine minutes. A pair is now checked modulo the smallest power of its prime that still covers every solution. Each other prime is checked at the cheapest level that still gives the symbol. The rewritten `r2c3` proof compiled in 52 seconds.

  The 21 proofs were then written again with the code of this run, and all compiled in Lean. One test was corrected to expect the smaller modulus.

## Protocol

- **Claims and controls.** The held-out test's [`cases.json`](../../heldout/open34/cases.json) and the 30 controls that its [`check.py`](../../heldout/open34/check.py) writes, unchanged.
- **Engine.** Adynatos at [`a2b6040`](https://github.com/Porismo/Adynatos/commit/a2b604097c2a7b9369cb5f5dba705486c6ccd9ab) with its defaults: three rounds and no supplied facts. The quadratic identity search tries at most 150,000 candidates per equation.
- **Commands.** The four commands of the [held-out protocol](../../heldout/open34/README.md#commands), unchanged, run once from a clean checkout of Adynatos with absolute paths in place of `..`.

## Results

**Adynatos proved 21 of the 30 equations.** Every proof came from the quadratic identity search, and Lean and Nanoda accepted all 21. [`manifest.py verify`](run/logs/verify.log) bound each proof to its declaration. Adynatos proved none of the 30 controls, as the protocol requires. The 21 include the 15 that the first known-set run proved.

The run took place once, on 24 December 2026 from 20:40 to 21:31 UTC. Adynatos was at [`a2b6040`](https://github.com/Porismo/Adynatos/commit/a2b604097c2a7b9369cb5f5dba705486c6ccd9ab) with no local changes, and this repository was at [`2e43a66`](https://github.com/Porismo/Adynatos-research/commit/2e43a66f7e719fc61d4a3bb7721497bc86144f10). It used the same Apple-silicon Mac with 10 cores as the earlier runs, running Lean 4.37.0 and Python 3.15.2 ([`environment.json`](run/checks/environment.json)). Other work shared the machine, with load averages between 75 and 195, so these times do not compare with the earlier runs'. The controls and the baseline results match the held-out run's byte for byte.

| Step | Time | Result |
|---|---:|---|
| Checks | 50 s | Transcription confirmed, 30 control witnesses checked by Lean, each baseline 0 of 30 |
| Search | 923 s | 21 proved, 9 `UNKNOWN` |
| Verify | 52 s | Exit 0: the 21 proofs match the declarations |
| Controls | 2029 s | 0 proved, 30 `UNKNOWN` |

| Table 1 | Equation | First run | Adynatos | $H$ | $d$ | Candidates | As in the paper | New step | Control |
|---|---|---|---|---|---:|---:|---|---|---|
| `r1c1` | `y^3-y=x^4+2*x-2` | **PROVED** | **PROVED** | `y+x^2+4` | 1 | 359 | no | sign, no fibre | UNKNOWN |
| `r2c1` | `y^3+y=x^4+x+4` | **PROVED** | **PROVED** | `y+x^2+x` | 3 | 25 | no | sign, no fibre | UNKNOWN |
| `r3c1` | `y^3+x*y=x^4+4` | **PROVED** | **PROVED** | `y^2+y+x^2-x+2` | 3 | 509 | no |  | UNKNOWN |
| `r4c1` | `y^3+x*y=x^4+x+2` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r5c1` | `y^3+y^2+x*y=x^4+1` | UNKNOWN | **PROVED** | `y+x^2` | 3 | 7 | no | sign, 2 fibres | UNKNOWN |
| `r6c1` | `y^3+x*y=x^4+x+3` | UNKNOWN | **PROVED** | `3*y^2+6*x*y-y+4*x^2-x+1` and `3*y^2+4*y+2*x^2+3*x+6` | 2 and 2 | 72,123 and 134,248 | neither | pair modulo 8 | UNKNOWN |
| `r7c1` | `y^3+x*y=x^4-x-3` | **PROVED** | **PROVED** | `2*y+x^2+4*x+1` | -3 | 1,552 | yes |  | UNKNOWN |
| `r8c1` | `y^3+x*y=x^4+x-3` | **PROVED** | **PROVED** | `2*y+2*x^2+3` | 2 | 838 | no | sign, no fibre | UNKNOWN |
| `r9c1` | `y^3+x*y+y=x^4-x+1` | **PROVED** | **PROVED** | `4*y+x^2` | 2 | 236 | no | sign, 2 fibres | UNKNOWN |
| `r10c1` | `y^3+y^2=x^4+x+4` | **PROVED** | **PROVED** | `y+2*x+3` | 7 | 345 | yes |  | UNKNOWN |
| `r1c2` | `y^3-y^2=x^4+2*x+2` | **PROVED** | **PROVED** | `2*y+x^2-2*x-3` | -2 | 1,541 | yes |  | UNKNOWN |
| `r2c2` | `y^3+y^2=x^4+2*x-2` | **PROVED** | **PROVED** | `2*y-x^2+2*x-1` | -6 | 411 | yes |  | UNKNOWN |
| `r3c2` | `y^3-y^2+x*y=x^4+2` | **PROVED** | **PROVED** | `y^2+x*y+y+x^2+1` | -5 | 259 | no |  | UNKNOWN |
| `r4c2` | `y^3+y=x^4+x+6` | UNKNOWN | **PROVED** | `y-2*x+2` and `2*y+x^2-2*x-2` | 7 and 7 | 137 and 821 | neither | pair modulo 49; sign, 3 fibres | UNKNOWN |
| `r5c2` | `y^3+y=x^4+x-6` | **PROVED** | **PROVED** | `y^2-y+2*x^2-2*x+5` | 3 | 8,722 | no |  | UNKNOWN |
| `r6c2` | `y^3+2*y=x^4+x+4` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r7c2` | `y^3+y=x^4+2*x+4` | **PROVED** | **PROVED** | `y-2*x+2` | -2 | 137 | yes |  | UNKNOWN |
| `r8c2` | `y^3+y=x^4+2*x-4` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r9c2` | `y^3+x*y+y=x^4+4` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r10c2` | `y^3+x*y-y=x^4+4` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r1c3` | `y^3+x*y-y=x^4-4` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r2c3` | `y^3+x*y=x^4+x+4` | UNKNOWN | **PROVED** | `y^2+2*y+x^2+x+3` and `2*y+4*x+3` | 3 and 6 | 1,832 and 2,693 | one | pair modulo 8; sign, 1 fibre | UNKNOWN |
| `r3c3` | `y^3+x*y=x^4-x-4` | **PROVED** | **PROVED** | `y^2+x*y-2*y+x^2+4` | 3 | 3,204 | yes |  | UNKNOWN |
| `r4c3` | `y^3+x*y=x^4+x^2+2` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r5c3` | `y^3-y^2+y=x^4+x+2` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r6c3` | `y^3+y^2+y=x^4+x+2` | **PROVED** | **PROVED** | `y^2-x*y+2*x^2+7*x+7` | -21 | 122,644 | yes |  | UNKNOWN |
| `r7c3` | `y^3+y^2-y=x^4+x+2` | UNKNOWN | **PROVED** | `2*y+x+2` | 7 | 195 | yes | sign, 5 fibres | UNKNOWN |
| `r8c3` | `y^3+x*y-y=x^4+x+2` | UNKNOWN | UNKNOWN | — | | | | | UNKNOWN |
| `r9c3` | `y^3-y=x^4-x^2+x+2` | UNKNOWN | **PROVED** | `y+x^2+x` and `8*y+3*x+2` | 7 and 7 | 25 and 20,093 | both | pair modulo 7; sign, 2 fibres; sign, 6 fibres | UNKNOWN |
| `r10c3` | `y^3-y=x^4-x^2+x-2` | **PROVED** | **PROVED** | `2*y-x^2-x+3` | -5 | 786 | yes |  | UNKNOWN |

$H$ is the identity the search found, and Candidates gives its position in the search order. A pair lists both identities. The search returns a pair only after it has tried its whole budget without finding a single identity. As in the paper says whether the paper uses the same $H$, up to sign, and for a pair whether it uses one or both. New step names the steps added since the first known-set run that the proof uses: a pair and the modulus of its cover, or the sign through the curve and the number of $x$ between its cuts. With no fibre, the cuts leave no integer between them. The last column is the search on the shifted equation, which has a solution and must stay unproved.

### What the outputs hold

- [`run/checks`](run/checks/) holds the 30 controls, the baseline results and the environment.
- [`run/proofs`](run/proofs/) holds the search: its inputs, the Lean it generated, `search.log`, `audit.json`, the export `proof.ndjson.gz` and the Nanoda log, with a `SHA256SUMS` manifest. The plan behind each proof is in `audit.json` under `results`. Rendering the proofs as terms failed, as `term_rendering.log` shows, so Lean and Nanoda checked the tactic replay, as the engine does in that case.
- [`run/controls`](run/controls/) holds the same for the controls.
- [`run/logs`](run/logs/) holds each command's output, and `run.log` holds the start time and exit code of each step.

The checker that this repository's CI pins, at `64bae31`, rebuilds the export of `run/proofs` from its Lean sources byte for byte ([`recheck.log`](run/logs/recheck.log)).

## What it shows

The two steps take the search from 15 to 21 of the 30 equations. Each proof starts from the equation alone and passes both checkers.

- **The sign through the curve** settled `r5c1` and `r7c3`, as planned. For `r7c3` the search finds the paper's identity, and five empty fibres cover the $x$ where $G<0$. For `r5c1` it finds $H=y+x^2$ at candidate 7, before the paper's identity at candidate 207, and two empty fibres cover the gap.
- **Pairs** settled `r2c3`, `r6c1` and `r9c3`, as planned. Only the pair for `r9c3` is the paper's. The paper's pair for `r6c1` lies past the budget, at candidates 224,270 and 252,481, and the search finds another pair within it.
- **`r4c2`** also fell to a pair, not to the faster screen or better order that was planned. The paper's single identity lies past the budget, at candidate 399,738, and the pair the search finds is at candidates 137 and 821. Neither the screen nor the order changed.
- **`r4c3`** stays open. The paper's second identity for it lies past 4 million candidates in the search order, and the search found no other pair within the budget.

The sign step also changed 4 of the 15 earlier proofs. Before, the search proved $T\ge0$ for a linear $H$ only when $G$ was constant or quadratic. For `r1c1`, `r2c1` and `r8c1` it now accepts a linear $H$ whose $G$ has degree four and nonnegative coefficients beyond the cuts, with no integer between them. For `r9c1` it needs two fibres. Each of the four identities comes earlier in the search order than before, with a smaller Bezout constant: for `r1c1`, $N=66$ in place of 1216.

Nine equations remain open to the search:

- `r4c3`;
- `r4c1`, which needs Proposition 9 of the paper, whose $d$ depends on $x$;
- `r6c2` and `r8c2`, which the paper settles together;
- `r9c2`, `r10c2`, `r1c3`, `r5c3` and `r8c3`, which need cubic reciprocity.

This run measures a method on the problems that shaped it, more directly than the first known-set run did: both steps were written for named equations of this set. It shows that the argument for 21 of the 30 equations can now be found and checked from the equation alone. It does not show how the search would do on curves it has not seen.
