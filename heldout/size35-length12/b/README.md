# Batch `b`: the engine with the composer

The second batch of the [held-out test on curves of size 35 and of length at most 12](../README.md). It is opened to measure one change to Adynatos, and this page is its protocol, frozen before any run. [The one run](#results) proved 32 of the 58 equations it scores.

## Why this batch is opened

[The one run of batch `a`](../README.md#results) proved 12 of its 61 equations, with Adynatos at `330a499`. Thirty of the 61 lay outside the input of the quadratic identity search, 28 of them only because the coefficient of $y^3$ is not $\pm1$. A search on the known curves also showed that the writing of an equation changes what the search finds.

[The composer](https://github.com/Porismo/Adynatos/pull/68) answers both. When no method has a step for an equation as written, the engine looks for a chain of at most two reductions to an equation that the quadratic identity search reads and has not searched. There are two reductions, the mirror $y\mapsto-y$ and the scaling $Y=by$ that makes $ay^n$ monic, and Lean checks each one.

The composer was built on batch `a`, after that batch was spent, and with it the engine proves 30 of those 61 equations. **That 30 is a development number.** Batch `b` gives the same engine a number on equations it was not built on.

## What is held out, and what is not

- **The equations are new to the engine.** Adynatos has been run on none of the 60, as far as this repository records, and no file here states one of them before this commit. Two equations are exceptions, and both are reported apart from the score.
- **The method is not new to them.** The quadratic identity search implements the argument of the paper that states these curves, as the [first protocol](../README.md#what-is-held-out-and-what-is-not) says. The composer was built on batch `a`, which the same deal took from the same two folders. A proof here shows that the search and the composer carry over to curves they were not built on. It does not show that Adynatos can find a new argument.
- **A count over these equations pointed at the scaling.** Before the first freeze we counted the leading coefficients of all 180 statements: 72 of the 139 equations of length at most 12 have a coefficient of $y^3$ other than $\pm1$. That count covers batches `b` and `c`, and the first protocol requires a later change that widens the input to say so. The scaling is such a change. No equation of batch `b` guided how the composer works, but a count over all 180 helped choose what to build.
- **`E13494648_5` was searched by accident.** After the first freeze, a scan of made-up curves ran the search of Adynatos, outside the engine, on the scaled form of this equation. The [first README](../README.md#after-the-run) records the scan. It read one result, for an equation of batch `c`. **`E13494648_5` is reported apart from the score.**
- **`E4110020521477_2` is in a test of the composer.** It is the first equation of (25) in the paper, $4y^3+xy=2x^4-1$, which the paper displays as open. The certificates repository has since settled it, and writes it with $-y$ for $y$. [`build.py`](../build.py) names it. The engine's [`test_compose.py`](https://github.com/Porismo/Adynatos/blob/f9f90fbe73caf4438030afbc7a74b65aec297d8a/test_compose.py) holds the paper's writing as a literal at the pinned commit: `test_scaling` computes its scaling, with the factor 2 and the image $Y^3+xY-4x^4+2$, and does not search it. [`sealed.py`](../sealed.py) found the match at this freeze. The author of the composer then searched the record of that work by script, for every writing of the curve, and reports that no method and no composer was started on the curve, on its mirror or on its image. That search covers the building of the composer and both repositories, not earlier work on the engine, and it was not repeated for this protocol. **`E4110020521477_2` is reported apart from the score too.**
- **What the scan covered.** `sealed.py` compares polynomials with the 180 equations up to an overall sign, the two mirrors and the roles of the variables, and prints names only. In the files of Adynatos at the pinned commit it read 751 polynomials, and `E4110020521477_2` is the one equation of the 180 among them. In the files of this repository at `033f6c5`, the commit before this one, it read 5,252. Of the 180 they state the 61 of batch `a` and one equation of batch `c`, which the [first README](../README.md#after-the-run) now records. It also built the 4,091 images, under at most two reductions, of the 845 distinct polynomials in both. Among those are the known curves and the equations of batch `a`, which the composer was built on. No image is an equation of batch `b` or `c`. The scan reads the polynomials it can parse, so it is a search and not a proof.
- **What was read before this freeze.** The names of the 60 equations in [`batches.json`](../batches.json). The statements of `E993538_5` and `E10235625_2`, which were printed in full while checking the download before the first freeze. The statement of `E4110020521477_2`, which the paper displays. No proof, certificate or method of any of the 60. Scripts read the 60 statements only to deal them, in `build.py`, and to compare them, in `sealed.py`, and both print names only.
- **What was not counted.** How many of these 60 fit the input of the search, with or without a reduction. The first protocol counted that for all 180 and for batch `a` only.

## Protocol

- **Claims.** [`cases.json`](cases.json) declares the 60 equations that [`batches.json`](../batches.json) names for batch `b`: 14 of size 35 and 46 of length at most 12. [`build.py --open b`](../build.py) writes it after this commit, from the certificates repository at the pinned commit. As for batch `a`, each equation is declared over the integers as that repository writes it, $P(x,y)=0$, with the goal that it has no solution.
- **Transcription.** [`check.py`](../check.py) requires the cases to be the batch that `batches.json` names. It recomputes each equation's size and length, and requires size 35 in the first group, and size above 35 with length at most 12 in the second. It confirms that no equation of the batch, and not the open equation either, has an integer solution with $\lvert x\rvert\le5000$.
- **Engine.** Adynatos at [`f9f90fb`](https://github.com/Porismo/Adynatos/commit/f9f90fbe73caf4438030afbc7a74b65aec297d8a), the head of its `main` on 26 December 2026 once the composer was merged, with its defaults: three rounds and no supplied facts. Its files are those of the commit the composer was measured at while it was built, `6f83e90`. The quadratic identity search tries at most 150,000 candidates in one search. The composer chains at most two reductions, and each image that the search reads and has not searched is one more search.
- **Controls.** For each equation, the same polynomial with its constant term shifted so that $x=y=1$ solves it. Lean checks the 60 witnesses. Adynatos must prove none of them.
- **Baselines.** Lean's `grind`, `grind +suggestions` and `aesop`, each on exactly the compiled statements.
- **The open equation.** [`open.json`](../open.json) declares $4y^3+y=x^5+x+1$. It is searched with the same command and reported apart. It has no control and counts toward nothing.
- **The score.** The number of equations that Adynatos proves among the 58 other than `E13494648_5` and `E4110020521477_2`: 14 of size 35 and 44 of length at most 12. A proof counts when Lean and Nanoda accept it and `manifest.py verify` binds it to its declaration. The two equations stay in the cases, because `build.py` and `check.py` require the batch as it was dealt. They are searched with the rest, and each result is reported on a line of its own. Their controls count with the other controls.
- **What is reported.** Every equation's result, proved or not. For each proof, whether the engine found its step for the equation as written or through a chain, and the reductions of that chain. The counts by group, the controls and the baselines. The engine tries a reduction only for an equation that no method has a step for as written. So the proofs of equations as written are the proofs that the same engine finds without the composer, and that engine is not run apart on this batch. Beside these stand the two numbers of batch `a`: 12 of 61 with the engine at `330a499`, which is a held-out number, and 30 of 61 with the composer, which is not.
- **One run.** The run happens once, with the commands below, on one machine. Nothing in the engine, the inputs or this protocol changes between this commit and the results. The outputs are committed as produced, and every equation's result is published, proved or not. If the machine or the toolchain stops a command, that command is run again unchanged and the results say so. The search counts candidates, not seconds, so a second start cannot find more than the first. A failure of the engine is a result. If the search stops with an error, no equation counts as proved, and what a later look finds is reported apart from the score.
- **Rehearsal.** [`run.sh`](../run.sh) and [`results.py`](../results.py) were rehearsed on batch `a`, which is spent, with the engine at the pinned commit. The search and its verification gave the development number again: 30 of 61, with 12 proofs of equations as written, 2 through the mirror, 11 through the scaling and 5 through both. No command was run on an equation of batch `b`.

## Commands

From a checkout of Adynatos at `f9f90fb` inside this repository, with its toolchain, as in the [main README](../../../README.md#check-the-proofs):

```sh
cd adynatos
run=../heldout/size35-length12/b/run
lake env python3 -BS ../heldout/size35-length12/check.py . b "$run/checks"
lake env python3 -BS manifest.py manifest ../heldout/size35-length12/b/cases.json --batch --out "$run/proofs"
lake env python3 -BS manifest.py verify ../heldout/size35-length12/b/cases.json --batch --out "$run/proofs"
lake env python3 -BS manifest.py manifest "$run/checks/controls.json" --batch --out "$run/controls"
lake env python3 -BS manifest.py manifest ../heldout/size35-length12/open.json --batch --out "$run/open"
```

The first command writes the controls and the baseline results. The second searches the 60 equations, and the third checks its proofs against the declarations. The fourth searches the controls and the last searches the open equation.

[`run.sh`](../run.sh) runs these five and keeps their output:

```sh
cd adynatos
sh ../heldout/size35-length12/run.sh b ../heldout/size35-length12/b/run
```

It runs the checks first. The search with its verification, the controls and the open equation then run side by side. It writes the output of each command to `run/logs`, and the commits, the times and the load of the machine to `run/logs/run.log`.

[`results.py`](../results.py) prints the tables of the results from those outputs.

The scan of this freeze, with `certificates` a checkout of the certificates repository at the pinned commit and `main` a checkout of this repository at `033f6c5`:

```sh
python3 -BS heldout/size35-length12/sealed.py certificates --files adynatos
python3 -BS heldout/size35-length12/sealed.py certificates --files main
python3 -BS heldout/size35-length12/sealed.py certificates --images adynatos adynatos main
```

## Results

**Adynatos proved 32 of the 58 equations: 8 of the 14 of size 35 and 24 of the 44 of length at most 12.** Fourteen of the proofs are of equations as written. The other 18 came through the composer: 5 through the mirror, 10 through the scaling and 3 through both. Lean and Nanoda accepted all 32, and [`manifest.py verify`](run/logs/verify.log) bound each proof to its declaration. `grind`, `grind +suggestions` and `aesop` proved none of the 60. Adynatos proved none of the 60 controls, as the protocol requires, and it did not settle the open equation.

**The two equations reported apart both stayed `UNKNOWN`.** `E13494648_5` and `E4110020521477_2` were searched with the rest and neither was proved, so the count with them is 32 of 60.

The run took place once, on 26 December 2026 from 20:08 to 21:03 UTC. Adynatos was at `f9f90fb` with no local changes. This repository was at [`abd5971`](https://github.com/Porismo/Adynatos-research/commit/abd59711be2bdf5f770a09ba45bcc224b3445f80), the commit that opened the batch. It follows the freeze, [`1cd3125`](https://github.com/Porismo/Adynatos-research/commit/1cd3125777558df11e534d7d8c8c84d3f1f3e581), and adds only `cases.json`. The machine was the Apple-silicon Mac with 10 cores of the earlier runs, with Lean 4.37.0 and Python 3.15.2 ([`environment.json`](run/checks/environment.json)). Other work shared it, with load averages between 50 and 90 when the commands started, so the times say little. [`run.sh`](../run.sh) ran the five commands once each, and no command was started a second time. Nothing in the engine, the inputs or the protocol changed after the freeze. [`run/`](run/) holds the outputs as produced.

| Step | Time | Result |
|---|---:|---|
| Checks | 55 s | Transcription confirmed, 60 control witnesses checked by Lean, each baseline 0 of 60 |
| Search | 2088 s | 32 proved, 28 `UNKNOWN` |
| Verify | 70 s | Exit 0: the 32 proofs match the declarations |
| Controls | 3274 s | 0 proved, 60 `UNKNOWN` |
| Open equation | 42 s | `UNKNOWN` |

The tables below leave out the two equations reported apart, except for their own rows in the last one. [`results.py`](../results.py) printed the three tables of this batch from the outputs.

### What the search reads

The search reads 32 of the 58 equations as written and 19 more after a scaling. Seven it reads under no chain: five have degree five in $x$, and two have a term $2y^4$ and no cubic term.

| Group | The search reads it | Equations | Proved |
|---|---|---:|---:|
| Size 35 | As written | 14 | 8 |
| Length at most 12 | After a scaling | 19 | 13 |
| Length at most 12 | As written | 18 | 11 |
| Length at most 12 | No: degree 4 in $x$ and 4 in $y$ | 2 | 0 |
| Length at most 12 | No: degree 5 in $x$ and 3 in $y$ | 5 | 0 |

### How each proof was found

| Group | Proved | As written | Mirror | Scaling | Scaling and mirror |
|---|---:|---:|---:|---:|---:|
| Size 35 | 8 | 5 | 3 | 0 | 0 |
| Length at most 12 | 24 | 9 | 2 | 10 | 3 |

A proof as written is one whose step the engine found for the equation as the certificates repository writes it. The engine tries a reduction only when no method has such a step, so these 14 are the proofs that the same engine finds without the composer. A proof through the mirror is of an equation that the search reads as written and finds nothing for. It finds an identity for the image under $y\mapsto-y$.

### Beside batch `a`

| Batch | Engine | The number is | Proved | As written | Mirror | Scaling | Scaling and mirror |
|---|---|---|---:|---:|---:|---:|---:|
| `a` | `330a499`, before the composer | held out | 12 of 61 | 12 | | | |
| `a` | `f9f90fb`, with the composer | a development number | 30 of 61 | 12 | 2 | 11 | 5 |
| `b` | `f9f90fb`, with the composer | held out | 32 of 58 | 14 | 5 | 10 | 3 |

The first row is [the one run of batch `a`](../README.md#results). The second is the number the composer was built to, which the rehearsal of this protocol gave again with the split shown. Its outputs are not kept here.

### Every equation

| Equation | As the certificates repository writes it | Size | The search reads it | Adynatos | Chain | $H$ | $d$ | Candidates | Control |
|---|---|---:|---|---|---|---|---:|---:|---|
| `E10235625_2` | `x^4+x+y^3+4*y-1=0` | 35 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E1064505_8` | `x^4+x*y+x+y^3+y-3=0` | 35 | as written | **PROVED** | — | `y-x^2-1` | -5 | 12 | UNKNOWN |
| `E131016_115` | `x^4+x+y^3-y^2-y+3=0` | 35 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E1703208_5` | `x^4+x*y+x+y^3-y+3=0` | 35 | as written | **PROVED** | $Y=-y$ | `6*Y+2*x^2-9` | 2 | 86,627 | UNKNOWN |
| `E17326866_1` | `x^4+x+y^3+2*y^2+1=0` | 35 | as written | **PROVED** | $Y=-y$ | `2*Y+x` | 7 | 31 | UNKNOWN |
| `E212901_32` | `x^4+x*y+x+y^3-5=0` | 35 | as written | **PROVED** | — | `2*y+x^2+1` | 1 | 85 | UNKNOWN |
| `E2270944_3` | `x^4+x*y-x+y^3+5=0` | 35 | as written | **PROVED** | — | `y^2+2*x^2+x+2` and `y^2+2*x*y+y+3*x^2+4*x+4` | 6 and 3 | 44,986 | UNKNOWN |
| `E3974152_1` | `x^4+x^2+x*y+y^3+3=0` | 35 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E5109624_1` | `x^4+x*y+2*x+y^3+3=0` | 35 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E567736_23` | `x^4+x*y+y^3-y^2+3=0` | 35 | as written | **PROVED** | — | `y^2-2*y+x^2+x+3` and `y^2+x*y+2*x^2-2*x+5` | 3 and 3 | 8,778 | UNKNOWN |
| `E7860960_1` | `x^4+2*x+y^3+y+5=0` | 35 | as written | **PROVED** | $Y=-y$ | `Y+x^2+2*x+1` | 3 | 159 | UNKNOWN |
| `E9040104_1` | `x^4+2*x+y^3+y^2+3=0` | 35 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E9083776_1` | `x^4+x*y+y^3+7=0` | 35 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E993538_5` | `x^4+x^2+x*y+y^3-y+1=0` | 35 | as written | **PROVED** | — | `y-x` | -5 | 3 | UNKNOWN |
| `E10565354059_10` | `4*x^4+x*y+y^3-y-1=0` | 79 | as written | **PROVED** | — | `y^2+2*x^2` | 1 | 36 | UNKNOWN |
| `E11070852_1` | `x^4+2*x*y+x+y^3+2=0` | 36 | as written | **PROVED** | $Y=-y$ | `Y+1` | 3 | 4 | UNKNOWN |
| `E112837530_1` | `2*x^4+x*y+x+y^3+y+1=0` | 49 | as written | **PROVED** | — | `y^2-3*y+x^2+4` | 3 | 3,165 | UNKNOWN |
| `E1331996_5` | `x^4+x*y^2+y^3-y+2=0` | 36 | as written | **PROVED** | — | `y^2+3*x*y+2*y+3*x^2+5*x+3` | 7 | 89,613 | UNKNOWN |
| `E13494648_5`, apart | `x^4+x+2*y^3-y+3=0` | 39 | after $Y=2y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E1403272_1` | `x^5+x*y+y^3+3=0` | 47 | No: degree 5 in $x$ and 3 in $y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E14619202_3` | `x^4+x*y-x+2*y^3+1=0` | 39 | after $Y=2y$ | **PROVED** | $Y=2y$ | `2*Y+3*x^2-3*x+5` | 3 | 18,571 | UNKNOWN |
| `E15045004_1` | `2*x^4+x*y+y^3+2=0` | 46 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E15045004_3` | `2*x^4+x*y-x+y^3+2=0` | 48 | as written | **PROVED** | — | `6*y+4*x^2+3` and `4*y^2-5*y+4*x^2+3` | -6 and 1 | 75,106 | UNKNOWN |
| `E1505777806_3` | `x^4+x*y-x+3*y^3+1=0` | 47 | after $Y=3y$ | **PROVED** | $Y=-3y$ | `2*Y+2*x^2-3` | 6 | 839 | UNKNOWN |
| `E15800490_53` | `-x^4+2*x+2*y^4+y+1=0` | 55 | No: degree 4 in $x$ and 4 in $y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E1645404064616962_1` | `x^4+x*y+6*y^3+1=0` | 69 | after $Y=6y$ | **PROVED** | $Y=6y$ | `Y+2*x^2+3` | -3 | 373 | UNKNOWN |
| `E17895590079_46` | `x^4+x+4*y^3-y^2-1=0` | 55 | after $Y=4y$ | **PROVED** | $Y=4y$ | `3*Y^2-2*Y+4*x^2-4*x+4` | 3 | 100,083 | UNKNOWN |
| `E1937044265_2` | `2*x^4+x*y+2*y^3+y-1=0` | 55 | after $Y=2y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E1993463030_1` | `3*x^4+x*y+y^3+y+1=0` | 63 | as written | **PROVED** | — | `6*y-4*x^2+5` | -2 | 43,013 | UNKNOWN |
| `E2014164429406309599_10` | `x^4+x+8*y^3-y-1=0` | 85 | after $Y=4y$ | **PROVED** | $Y=4y$ | `Y+4*x-2` | -2 | 691 | UNKNOWN |
| `E20532669209_2` | `3*x^4+x*y+2*y^3-1=0` | 69 | after $Y=2y$ | **PROVED** | $Y=2y$ | `Y+2*x^2+1` | 1 | 72 | UNKNOWN |
| `E210853875_2` | `x^4+x+2*y^3+3*y-1=0` | 41 | after $Y=2y$ | **PROVED** | $Y=2y$ | `Y^2-2*x*Y-Y+4*x^2-2*x+4` | 3 | 31,180 | UNKNOWN |
| `E215888_13` | `x^5-x*y+y^3+4=0` | 48 | No: degree 5 in $x$ and 3 in $y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E22567506_5` | `2*x^4+x*y+x+y^3-y+1=0` | 49 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E2280317_4` | `x^5+2*x*y+y^3-2=0` | 50 | No: degree 5 in $x$ and 3 in $y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E232642671027_2` | `x^4+x*y+x+4*y^3-1=0` | 55 | after $Y=2y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E24381586290_1` | `4*x^4+x+y^3+y+1=0` | 77 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E2631135_2` | `x^5+x*y+x+y^3+y-1=0` | 49 | No: degree 5 in $x$ and 3 in $y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E2633415_212` | `-x^4+x+2*y^4+y-2=0` | 54 | No: degree 4 in $x$ and 4 in $y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E2806544_1` | `x^5+x*y+y^3+4=0` | 48 | No: degree 5 in $x$ and 3 in $y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E30090008_1` | `2*x^4+x*y+y^3+3=0` | 47 | as written | **PROVED** | $Y=-y$ | `2*Y+2*x^2+2*x+1` | 1 | 842 | UNKNOWN |
| `E30706875_2` | `x^4+2*x+y^3+4*y-1=0` | 37 | as written | **PROVED** | — | `y-2*x-1` | -2 | 53 | UNKNOWN |
| `E3471924_5` | `2*x^4+x+y^3-y+2=0` | 46 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E35297894_5` | `2*x^4+x*y^2+y^3-y+1=0` | 51 | as written | **PROVED** | — | `y^2-2*y+x^2+1` | 3 | 242 | UNKNOWN |
| `E35791180158_23` | `x^4+x+4*y^3-y^2+1=0` | 55 | after $Y=4y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E37612510_3` | `2*x^4+x*y-x+y^3+y+1=0` | 49 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E4028328858812619198_5` | `x^4+x+8*y^3-y+1=0` | 85 | after $Y=4y$ | **PROVED** | $Y=4y$ | `Y-1` | -2 | 5 | UNKNOWN |
| `E4110020521477_2`, apart | `2*x^4+x*y+4*y^3-1=0` | 69 | after $Y=2y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E421707750_1` | `x^4+x+2*y^3+3*y+1=0` | 41 | after $Y=2y$ | **PROVED** | $Y=2y$ | `Y+2*x` | -3 | 21 | UNKNOWN |
| `E4876317258_23` | `4*x^4+x+y^3-y^2+1=0` | 79 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E73096010_3` | `x^4+x*y-x+2*y^3+y+1=0` | 41 | after $Y=2y$ | **PROVED** | $Y=-2y$ | `3*Y+4` | 3 | 890 | UNKNOWN |
| `E7309601_18` | `x^4+x*y-2*x+2*y^3-1=0` | 41 | after $Y=2y$ | **PROVED** | $Y=2y$ | `Y-5*x^2-4*x-2` | -5 | 11,552 | UNKNOWN |
| `E752888903_6` | `x^4+x*y-x+3*y^3-1=0` | 47 | after $Y=3y$ | **PROVED** | $Y=3y$ | `3*Y+x^2-4*x-8` | -21 | 60,373 | UNKNOWN |
| `E77547557009_6` | `x^4+x*y-x+4*y^3-1=0` | 55 | after $Y=2y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E79806223718_1` | `2*x^4+x*y+3*y^3+1=0` | 61 | after $Y=3y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E8679810_23` | `2*x^4+x+y^3-y^2+y+1=0` | 49 | as written | UNKNOWN |  | — |  |  | UNKNOWN |
| `E8687179650_1` | `x^4+x+3*y^3+2*y+1=0` | 47 | after $Y=3y$ | **PROVED** | $Y=-3y$ | `Y+3*x^2+3*x` | 3 | 742 | UNKNOWN |
| `E88708750_1` | `x^4+x*y+y^3+4*y+1=0` | 37 | as written | **PROVED** | — | `2*y+2*x^2-1` and `y^2-2*y+2*x^2+x+2` | -6 and 1 | 1,880 | UNKNOWN |
| `E89477950395_2` | `x^4+x+4*y^3+y-1=0` | 53 | after $Y=2y$ | UNKNOWN |  | — |  |  | UNKNOWN |
| `E980766_53` | `-x^4+2*x+y^3+2*y^2+1=0` | 37 | as written | **PROVED** | — | `y-x` | -5 | 3 | UNKNOWN |

The chain is the substitution that the proof makes: $Y=2y$ is a scaling and $Y=-y$ is the mirror. $H$, $d$ and the number of candidates are those of the identity $HT=U^2+dV^2$ that the search found, with $H$ in the variables of the image. Two values stand for a pair of identities. The last column is the search on the shifted equation, which has a solution and must stay unproved.

### What it shows

- **The composer carries over.** On equations it was not built on, the engine proves 32 of 58, which is 55%. On batch `a`, where the composer was built, it proves 30 of 61, which is 49%. The held-out number is not below the development number. A rate over about 60 equations is uncertain by some 13 points either way, so the two do not differ.
- **The reductions add 18 proofs to 14.** Without the composer the same engine proves 14 of these 58. That is close to the 12 of 61 that the engine at `330a499` proved on batch `a`, where the composer also adds 18. Here 13 of the 18 need the scaling, and they are 13 of the 19 equations that the search reads only after one.
- **The mirror alone adds 5.** The search reads those equations as written and finds no identity, and it finds one after $y\mapsto-y$. The [first run](../README.md#what-it-shows) showed the same effect of the writing on the known curves.
- **What it does not reach.** 26 of the 58 stay unproved. Seven lie outside the input of the search under every chain. For the other 19 the search reads the equation or an image of it and finds no identity within 150,000 candidates a search. The open equation $4y^3+y=x^5+x+1$ has degree five in $x$, so the search does not read it either.
- **What it does not show.** The method is the argument of the paper that states these curves. A proof here is an implementation carrying over to the paper's further curves, as on batch `a`. It is not a new argument.

### What the outputs hold

- [`run/checks`](run/checks/) holds the 60 controls, the baseline results and the environment.
- [`run/proofs`](run/proofs/) holds the search: its inputs, the Lean it generated, `search.log`, `audit.json` and the exported proofs, with a `SHA256SUMS` manifest. [CI](../../../.github/workflows/ci.yml) replays and rebuilds it with the checker of Adynatos at `64bae31`, the commit it pins. That checker accepts the composed steps: `recheck.py --rebuild` there rebuilds the export from the saved sources byte for byte and checks its 38,929 declarations. The pin stays where it was.
- [`run/controls`](run/controls/) and [`run/open`](run/open/) hold the searches on the controls and on the open equation.
- [`run/logs`](run/logs/) holds the output of each command, and [`run.log`](run/logs/run.log) the commits, the times and the load of the machine.

## After the run

**Batch `b` is spent.** It is a known set from here on, and later changes to the engine may be developed on it.

**Batch `c` stays sealed.** The [first README](../README.md#after-the-run) names what a protocol that opens it must disclose: the two equations that the scan of made-up curves searched, and the one that is in the traces of earlier runs.
