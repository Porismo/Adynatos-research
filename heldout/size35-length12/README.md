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
| `a` | 14 | 47 | 61 | Opened by this protocol |
| `b` | 14 | 46 | 60 | Sealed |
| `c` | 13 | 46 | 59 | Sealed |

**Batches `b` and `c` are sealed.** No file here states their equations. Nobody runs Adynatos on them, or reads their proofs, until a protocol for that batch is committed here. `build.py --open b` then writes its cases. They are kept for later changes to the engine, so that each change can be measured on curves that no earlier version was run on.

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

Not run yet. This section is written after the one run.
