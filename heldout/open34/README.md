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

Not run yet.
