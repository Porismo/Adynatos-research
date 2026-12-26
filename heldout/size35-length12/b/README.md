# Batch `b`: the engine with the composer

The second batch of the [held-out test on curves of size 35 and of length at most 12](../README.md). It is opened to measure one change to Adynatos, and this page is its protocol, frozen before any run.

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
