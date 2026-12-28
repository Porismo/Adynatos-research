# Curves of size 35 and of length at most 12

A held-out test of Adynatos on equations it has not seen, frozen before any run. Bogdan Grechuk and Eugene Go, in [Certifying non-existence of integer points on curves](https://arxiv.org/abs/2610.18916) (arXiv:2610.18916v1, 12 October 2026), applied their methods to 211 two-variable equations that had resisted the known ones. Their [certificates repository](https://github.com/II-eugene-II/diophantine-certificates) states 210 of them, each with a proof formalized in Lean that it has no integer solution:

| Folder there | Equations | Number |
|---|---|---:|
| `h_le_34` | Size at most 34: Table 1 of the paper | 30 |
| `h_eq_35` | Size 35 | 41 |
| `l_le_12` | Size above 35 and length at most 12 | 139 |

Adynatos knows the first 30. They are the [held-out test](../open34/README.md) on which it proved nothing, and then the [known set](../../known/open34-pairs/README.md) on which its search for quadratic identities was built. **This test takes the other 180.**

## What is held out, and what is not

- **The equations are new to the engine.** None of the 180 was given to Adynatos before this protocol was committed, and none guided its development.
- **The method is not new to them.** The quadratic identity search implements the argument of this same paper, and it was written on the paper's 30 smallest curves. The certificates repository reports that a quadratic norm settles 128 of the 180. The other 52 need reciprocity graphs over $\mathbb Q$, $\mathbb Q(\omega)$, $\mathbb Q(i)$ or $\mathbb Q(\zeta_8)$, which Adynatos does not have. A proof here shows that the implementation carries over to curves it was not written on. It does not show that Adynatos can find a new argument.
- **What we read before the freeze.** The paper. The README of the certificates repository, as far as its table of methods. The 210 statement files (`Challenge.lean`), each one theorem with `sorry` for a proof. We read no proof, certificate or method of any of the 180. Four statements were printed in full while checking the download: `E775475570090_1` of batch `a`, `E993538_5` and `E10235625_2` of batch `b`, and `E105653540590_1` of batch `c`.
- **What we counted before the freeze.** The degrees and leading coefficients of the 180 statements, and from them how many fit the input of the quadratic identity search at the pinned commit. That search reads a curve with a single term of degree three or more in one variable $y$, namely $\pm y^3$, and degree at most four with a term $x^4$ in the other.

| Group | Equations | Fit that input | Do not fit |
|---|---:|---:|---|
| Size 35 | 41 | 41 | |
| Length at most 12 | 139 | 55 | 72 have a leading coefficient of $y^3$ other than $\pm1$, 9 have degree above four in $x$, 3 have no single cubic term |

So the search can reach at most 96 of the 180 as it stands, and at most 31 of the 61 in batch `a`. These counts cover the sealed batches too. A later change that widens this input was pointed there by them, and the protocol that opens a batch for it must say so.

## Three batches

[`build.py`](build.py) deals each of the two groups to three batches, in the order of the SHA-256 digests of the equation names. [`batches.json`](batches.json) names the equations of each batch and pins the certificates repository at commit [`3244965`](https://github.com/II-eugene-II/diophantine-certificates/tree/324496580cce50ef2f8ea97b92733c2ea1c454e5).

| Batch | Size 35 | Length at most 12 | Total | State |
|---|---:|---:|---:|---|
| `a` | 14 | 47 | 61 | Opened by this protocol, and [run once](#results) |
| `b` | 14 | 46 | 60 | Opened by [its own protocol](b/README.md), for the engine with the composer, and [run once](b/README.md#results) |
| `c` | 13 | 46 | 59 | Sealed |

**Batch `c` is sealed**, and batch `b` was until [its protocol](b/README.md) opened it. No file here states the equations of a sealed batch, apart from one polynomial of batch `c` that [a scan found](#after-the-run) in the traces of earlier runs. Nobody runs Adynatos on them, or reads their proofs, until a protocol for that batch is committed here. `build.py --open c` then writes its cases. A sealed batch is kept for a later change to the engine, so that the change can be measured on curves that no earlier version was run on.

## Protocol for batch `a`

- **Claims.** [`a/cases.json`](a/cases.json) declares each equation over the integers, with the goal that it has no solution. Each key is the equation's name in the certificates repository, and each equation is written as that repository writes it, $P(x,y)=0$, with the spaces removed.
- **Transcription.** `build.py` rebuilds the cases from a checkout of the certificates repository at the pinned commit. It reads each statement twice, from the theorem and from the comment above it, and the two must agree. [`check.py`](check.py) recomputes each equation's size, $h(P)=\sum_i \lvert a_i\rvert 2^{d_i}$, and length, $l(P)=\log_2\prod_i \lvert a_i\rvert 2^{d_i}$, and requires size 35 in the first group, and size above 35 with length at most 12 in the second. It also confirms that no equation of the batch, and not the open equation either, has an integer solution with $\lvert x\rvert\le5000$.
- **Engine.** Adynatos at [`330a499`](https://github.com/Porismo/Adynatos/commit/330a4993ad46b5731c3099b631b960be7c8e6461), the head of its `main` on 26 December 2026, with its defaults: three rounds and no supplied facts. The quadratic identity search tries at most 150,000 candidates per equation.
- **Controls.** For each equation, the same polynomial with its constant term shifted so that $x=y=1$ solves it. Lean checks the 61 witnesses. Adynatos must prove none of them.
- **Baselines.** Lean's `grind`, `grind +suggestions` and `aesop`, each on exactly the compiled statements.
- **The open equation.** [`open.json`](open.json) declares $4y^3+y=x^5+x+1$, the one two-variable equation of length at most 12 that is still open. The paper left two open, and the certificates repository has since settled the other. It is searched with the same command and reported apart. It has no control and counts toward nothing.
- **One run.** The run happens once, with the commands below, on one machine. Nothing in the engine, the inputs or this protocol changes between this commit and the results. The outputs are committed as produced, and every equation's result is published, proved or not.

A search on known curves was started before this commit and was still running when it was made: the engine at the pinned commit on the 30 curves of Table 1, written as the certificates repository writes them. That writing replaces $y$ by $-y$ in the table's. The search shows whether the writing changes what the engine finds. It uses no equation of this test, and its result is reported with the results.

## Commands

From a checkout of Adynatos at `330a499` inside this repository, with its toolchain, as in the [main README](../../README.md#check-the-proofs):

```sh
cd adynatos
run=$(mktemp -d)
lake env python3 -BS ../heldout/size35-length12/check.py . a "$run/checks"
lake env python3 -BS manifest.py manifest ../heldout/size35-length12/a/cases.json --batch --out "$run/proofs"
lake env python3 -BS manifest.py verify ../heldout/size35-length12/a/cases.json --batch --out "$run/proofs"
lake env python3 -BS manifest.py manifest "$run/checks/controls.json" --batch --out "$run/controls"
lake env python3 -BS manifest.py manifest ../heldout/size35-length12/open.json --batch --out "$run/open"
```

The first command writes the controls and the baseline results. The second searches the 61 equations, and the third checks its proofs against the declarations. The fourth searches the controls and the last searches the open equation. The second and fourth may run side by side: the search counts candidates, not seconds.

## Results

**Adynatos proved 12 of the 61 equations: 6 of the 14 of size 35 and 6 of the 47 of length at most 12.** Every proof came from the quadratic identity search, and Lean and Nanoda accepted all 12. [`manifest.py verify`](a/run/logs/verify.log) bound each proof to its declaration. `grind`, `grind +suggestions` and `aesop` proved none of the 61. Adynatos proved none of the 61 controls, as the protocol requires, and it did not settle the open equation.

The run took place once, on 26 December 2026 from 16:20 to 16:55 UTC. Adynatos was at `330a499` with no local changes, and this repository was at [`add771d`](https://github.com/Porismo/Adynatos-research/commit/add771d0a809a3754e95b070051c2ddffadab0ca), the commit that froze the test. It used the same Apple-silicon Mac with 10 cores as the earlier runs, with Lean 4.37.0 and Python 3.15.2 ([`environment.json`](a/run/checks/environment.json)). Other work shared the machine, with load averages between 250 and 300, so the times say little. The commands were the five above, with one fixed folder in place of `mktemp -d`. After the checks, the search with its verification, the controls and the open equation ran side by side. [`a/run/`](a/run/) holds the outputs as produced.

| Step | Time | Result |
|---|---:|---|
| Checks | 65 s | Transcription confirmed, 61 control witnesses checked by Lean, each baseline 0 of 61 |
| Search | 1780 s | 12 proved, 49 `UNKNOWN` |
| Verify | 61 s | Exit 0: the 12 proofs match the declarations |
| Controls | 2024 s | 0 proved, 61 `UNKNOWN` |
| Open equation | 51 s | `UNKNOWN` |

All 12 proofs are of equations that fit the input of the search. It proved none of the 30 that do not.

| Group | Input of the search | Equations | Proved |
|---|---|---:|---:|
| Size 35 | Fits | 14 | 6 |
| Length at most 12 | Fits | 17 | 6 |
| Length at most 12 | The coefficient of $y^3$ is 2 to 8 | 28 | 0 |
| Length at most 12 | Degree above four in $x$ | 2 | 0 |

| Equation | As the certificates repository writes it | Size | Fits the search | Adynatos | $H$ | $d$ | Candidates | Control |
|---|---|---:|---|---|---|---:|---:|---|
| `E10645050_1` | `x^4+x*y+x+y^3+2*y+1=0` | 35 | yes | **PROVED** | `2*y+x^2+1` | 1 | 85 | UNKNOWN |
| `E128544_53` | `-x^4+x*y+x+y^3+5=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E131016_35` | `x^4-x^2+x+y^3-y+3=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E1632241_8` | `x^4+x*y+y^3+y^2-3=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E1774175_6` | `x^4+x*y-x+y^3+2*y-1=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E20471250_1` | `x^4+x+y^3+4*y+1=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E3013368_5` | `x^4+x+y^3+y^2-y+3=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E524064_25` | `x^4+x+y^3-2*y+5=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E5650065_2` | `x^4+2*x+y^3+y^2+y-1=0` | 35 | yes | **PROVED** | `y^2+2*x^2+1` | 1 | 102 | UNKNOWN |
| `E567736_15` | `x^4+x*y-x+y^3-y+3=0` | 35 | yes | **PROVED** | `y^2+2*x^2+x+1` and `y^2-2*x*y+y+2*x^2-x+2` | 3 and 3 | 3,239 | UNKNOWN |
| `E567736_25` | `x^4+x*y+y^3-2*y+3=0` | 35 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E6141375_2` | `x^4+2*x+y^3+3*y-1=0` | 35 | yes | **PROVED** | `y-2*x-2` | -3 | 138 | UNKNOWN |
| `E8516040_1` | `x^4+x*y+x+y^3+y+3=0` | 35 | yes | **PROVED** | `2*y-4*x-3` | -2 | 2,678 | UNKNOWN |
| `E922571_8` | `x^4+2*x*y+y^3-3=0` | 35 | yes | **PROVED** | `y` | -3 | 1 | UNKNOWN |
| `E109644015_2` | `x^4+x*y+x+2*y^3+y-1=0` | 41 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E11283753_4` | `2*x^4+x*y+x+y^3-2=0` | 48 | yes | **PROVED** | `y^2+x*y+y+x^2+1` | 3 | 259 | UNKNOWN |
| `E114892895_2` | `2*x^5+x*y+y^3+y-1=0` | 79 | degree above four | UNKNOWN | — |  |  | UNKNOWN |
| `E121907931450_1` | `4*x^4+x+y^3+2*y+1=0` | 79 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E12794531250_1` | `x^4+x+y^3+8*y+1=0` | 43 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E146192020_1` | `x^4+x*y+2*y^3+y+2=0` | 40 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E15974796743854_1` | `x^4+x*y+5*y^3+1=0` | 61 | leading coefficient 5 | UNKNOWN | — |  |  | UNKNOWN |
| `E169476618655547086_1` | `x^4+x*y+7*y^3+1=0` | 77 | leading coefficient 7 | UNKNOWN | — |  |  | UNKNOWN |
| `E172941738_53` | `-x^4+x+y^3+4*y^2+1=0` | 43 | yes | **PROVED** | `3*y^2-y+x^2+x+1` | 3 | 1,229 | UNKNOWN |
| `E173017546_1` | `2*x^4+x*y+y^3+y^2+1=0` | 49 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E17456091721521349858_1` | `x^4+x*y+8*y^3+1=0` | 85 | leading coefficient 8 | UNKNOWN | — |  |  | UNKNOWN |
| `E178955900790_1` | `x^4+x+4*y^3+y+1=0` | 53 | leading coefficient 4 | UNKNOWN | — |  |  | UNKNOWN |
| `E188062550_1` | `2*x^4+x*y+y^3+2*y+1=0` | 49 | yes | **PROVED** | `y^2+2*x*y+4*x^2+4*x+2` | 1 | 21,260 | UNKNOWN |
| `E1898543151481110_1` | `x^4+x+6*y^3+y+1=0` | 69 | leading coefficient 6 | UNKNOWN | — |  |  | UNKNOWN |
| `E189854315148111_10` | `x^4+x+6*y^3-y-1=0` | 69 | leading coefficient 6 | UNKNOWN | — |  |  | UNKNOWN |
| `E20141644294063095990_1` | `x^4+x+8*y^3+y+1=0` | 85 | leading coefficient 8 | UNKNOWN | — |  |  | UNKNOWN |
| `E21130708118_5` | `4*x^4+x*y+y^3-y+1=0` | 79 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E2324453118_1` | `2*x^4+x*y+x+2*y^3+1=0` | 55 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E2366793637_2` | `2*x^5+x*y+2*y^3-1=0` | 85 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E255890625_2` | `x^4+x+y^3+6*y-1=0` | 39 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E2606153895_2` | `x^4+2*x+3*y^3+y-1=0` | 47 | leading coefficient 3 | UNKNOWN | — |  |  | UNKNOWN |
| `E34653732_1` | `x^4+x+y^3+2*y^2+2=0` | 36 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E3471924_25` | `2*x^4+x+y^3-2*y+2=0` | 48 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E357608172_5` | `2*x^4+x+2*y^3-y+2=0` | 54 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E357911801580_1` | `x^4+x+4*y^3+y+2=0` | 54 | leading coefficient 4 | UNKNOWN | — |  |  | UNKNOWN |
| `E365480050_1` | `x^4+x*y+2*y^3+2*y+1=0` | 41 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E36548005_6` | `x^4+x*y-x+2*y^3+y-1=0` | 41 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E3761251_12` | `2*x^4+x*y-x+y^3-2=0` | 48 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E3761251_8` | `2*x^4+x*y+y^3-3=0` | 47 | yes | **PROVED** | `y^2-2*x*y+2*x^2+3` and `y^2-2*x*y+2*x^2-4*x+7` | 2 and 6 | 63,173 | UNKNOWN |
| `E379708630296222_5` | `x^4+x+6*y^3-y+1=0` | 69 | leading coefficient 6 | UNKNOWN | — |  |  | UNKNOWN |
| `E3874088530_1` | `2*x^4+x*y+2*y^3+y+1=0` | 55 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E39796110_1` | `x^4+6*x+y^3+y+1=0` | 39 | yes | **PROVED** | `y-2*x` | -2 | 14 | UNKNOWN |
| `E39903111859_2` | `2*x^4+x*y+3*y^3-1=0` | 61 | leading coefficient 3 | UNKNOWN | — |  |  | UNKNOWN |
| `E41065338418_1` | `3*x^4+x*y+2*y^3+1=0` | 69 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E4517333418_1` | `x^4+x*y+x+3*y^3+1=0` | 47 | leading coefficient 3 | UNKNOWN | — |  |  | UNKNOWN |
| `E465285342054_1` | `x^4+x*y+x+4*y^3+1=0` | 55 | leading coefficient 4 | UNKNOWN | — |  |  | UNKNOWN |
| `E50598750_1` | `x^5+x+y^3+4*y+1=0` | 51 | degree above four | UNKNOWN | — |  |  | UNKNOWN |
| `E62109375_206` | `x^4+x-y^3+8*y-1=0` | 43 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E65786409_2` | `x^4+x*y+2*x+2*y^3-1=0` | 41 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E7309601_20` | `x^4+x*y+2*y^3-y-2=0` | 40 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E7522502_5` | `2*x^4+x*y+y^3-y+1=0` | 47 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E774817706_3` | `2*x^4+x*y-x+2*y^3+1=0` | 55 | leading coefficient 2 | UNKNOWN | — |  |  | UNKNOWN |
| `E775475570090_1` | `x^4+x*y+4*y^3+y+1=0` | 55 | leading coefficient 4 | UNKNOWN | — |  |  | UNKNOWN |
| `E77547557009_4` | `x^4+x*y+4*y^3-2=0` | 54 | leading coefficient 4 | UNKNOWN | — |  |  | UNKNOWN |
| `E884358_23` | `x^4+4*x+y^3-y^2+1=0` | 37 | yes | **PROVED** | `y+1` | -2 | 4 | UNKNOWN |
| `E918323898_1` | `2*x^4+x+y^3+2*y^2+1=0` | 51 | yes | UNKNOWN | — |  |  | UNKNOWN |
| `E949271575740555_2` | `x^4+x+6*y^3+y-1=0` | 69 | leading coefficient 6 | UNKNOWN | — |  |  | UNKNOWN |

$H$, $d$ and the number of candidates are those of the identity $HT=U^2+dV^2$ that the search found. The last column is the search on the shifted equation, which has a solution and must stay unproved.

### What it shows

- **The implementation carries over.** On the first held-out test Adynatos proved none of 30 curves. The method it then built on those 30 proves 12 of 61 curves it had never seen, which is 12 of the 31 it can read. That is an implementation of the paper's argument carrying over to the paper's further curves. It is not a new argument.
- **What the search can read limits it first.** Half of the batch, 30 of 61, lies outside its input, and 28 of those only because the coefficient of $y^3$ is not $\pm1$.
- **How the equation is written matters.** The search on the known curves that was running at the freeze finished at 16:26 UTC. As the certificates repository writes the 30 curves of Table 1, Adynatos at `330a499` proves 16. A second search after the run, on the same curves as the paper writes them, proves 21 at the same commit. The five it loses are `r5c1`, `r4c2`, `r2c3`, `r7c3` and `r9c3`, and [`calibration.json`](a/run/calibration.json) lists all 30. Lean and Nanoda accepted the proofs of both searches. The two writings differ by $y\mapsto-y$ for 28 curves and by $x\mapsto-x$ for two, and the search tries linear $H=\alpha y+\beta(x)$ with $\alpha>0$ only. This batch is written as the repository writes it, so the 12 are what the engine proves from that writing.

### What the outputs hold

- [`a/run/checks`](a/run/checks/) holds the 61 controls, the baseline results and the environment.
- [`a/run/proofs`](a/run/proofs/) holds the search: its inputs, the Lean it generated, `search.log`, `audit.json` and the exported proofs, with a `SHA256SUMS` manifest. [CI](../../.github/workflows/ci.yml) replays and rebuilds it.
- [`a/run/controls`](a/run/controls/) and [`a/run/open`](a/run/open/) hold the searches on the controls and on the open equation.
- [`a/run/logs`](a/run/logs/) holds the output of each command, and [`run.log`](a/run/logs/run.log) the commits and the times.

## After the run

**Batch `a` is spent.** It is a known set from here on, and later changes to the engine may be developed on it.

**Batch `b` is spent too.** [Its one run](b/README.md#results), on the engine with the composer that was built on batch `a`, proved 32 of the 58 equations it scores.

**Three sealed equations were searched by accident.** After the freeze, a scan of 198 made-up curves $ay^3+py=x^4+qx+k$, with $a\in\{2,3\}$, $p,q\in\{-1,0,1\}$ and $\lvert k\rvert\le5$, tried the substitution $Y=ay$ before the quadratic identity search. Three of those curves turned out to be equations of the sealed batches: `E13494648_5` of batch `b`, and `E26989296_5` and `E6747324_5` of batch `c`. The scan ran the search of Adynatos on their scaled forms, outside the engine, and one result was read: the search finds a pair of identities for the scaled form of `E6747324_5`. A run of the engine that included that equation was stopped within a minute, before it gave a result. A protocol that opens batch `b` or `c` must report these three apart from the rest.

**A scan found two more places.** At the freeze of batch `b`, [`sealed.py`](sealed.py) compared the polynomials in the files of this repository and of Adynatos with the 180 equations. `E4110020521477_2` of batch `b` is a polynomial in a unit test of the composer, and the [protocol of batch `b`](b/README.md) reports it apart. `E2176462936154_1` of batch `c` is a polynomial in the dilation traces of the three runs on the known curves, under the curve `r3c1`: [`heldout/open34`](../open34/run/proofs/dilation.json), [`known/open34`](../../known/open34/run/proofs/dilation.json) and [`known/open34-pairs`](../../known/open34-pairs/run/proofs/dilation.json). A protocol that opens batch `c` must say so.
