# Adynatos research

The research, the sum-of-three-cubes pilot and the saved proofs produced with [Adynatos](https://github.com/Porismo/Adynatos) up to commit [`64bae31`](https://github.com/Porismo/Adynatos/commit/64bae31489fcd4b2dfae9e50d8862ff13e0fbfbf), kept apart from the engine.

Each saved proof is a folder with a `SHA256SUMS` manifest. [CI](.github/workflows/ci.yml) replays every one with [Nanoda](https://github.com/ammkrn/nanoda_lib) and rebuilds every proof batch from its Lean sources, using Adynatos at that commit. The two known-set runs, [the first](known/open34/README.md) and [the second](known/open34-pairs/README.md), came from later commits, and the checker at `64bae31` replays and rebuilds them the same way. It also runs the 72 research tests there: the 48 in this repository's 11 test modules, and 24 from Adynatos's own test files that checked this research until it moved here.

## Contents

| Path | What it holds |
|---|---|
| [`research/known_cubics`](research/known_cubics/README.md) | 16 of 17 cubic targets, with controls. [`arguments.md`](research/known_cubics/arguments.md) challenges Proposition 8.11 of Lyczak, Mitankin and Uppal. |
| [`research/refutation`](research/refutation/README.md), [`reductions`](research/reductions/README.md), [`coupled`](research/coupled/README.md) | Three of the search methods, each replayed on its source problems |
| `research/godel`, `offsets`, `quotient_bound` | Three studies of sums of three cubes: [the limits of two methods](research/godel/README.md), [integer obstructions beyond compatible residues](research/offsets/README.md) and [a bound on a reduced difference quotient](research/quotient_bound/README.md) |
| [`pilots/three_cubes`](pilots/three_cubes/README.md) | The sum-of-three-cubes pilot |
| [`heldout/open34`](heldout/open34/README.md) | A held-out test: the 30 curves of size at most 34 that were open until 2026. [Its one run](heldout/open34/README.md#results) proved none of them. |
| [`heldout/size35-length12`](heldout/size35-length12/README.md) | A second held-out test: 180 curves of size 35 or of length at most 12 that Adynatos has not seen, in three batches. [The one run of batch `a`](heldout/size35-length12/README.md#results) proved 12 of its 61. [The one run of batch `b`](heldout/size35-length12/b/README.md#results), on the engine with the composer, proved 32 of the 58 it scores. Batch `c` is sealed. |
| [`known/open34`](known/open34/README.md) | The same 30 curves rerun as a known set, after Adynatos gained a search for quadratic identities. [It proved 15](known/open34/README.md#results). |
| [`known/open34-pairs`](known/open34-pairs/README.md) | The same 30 curves rerun after the search learned to prove the sign of $H$ through the curve and to pair identities. [It proved 21](known/open34-pairs/README.md#results). |
| [`docs`](docs/additive-factorization.md) | Additive factorization, and [its proof](docs/additive-proof.md) |
| `evidence`, `total_evidence`, `control_evidence`, `one_round`, `theorem_evidence`, `counterexamples` | The saved proofs behind the results in the [Adynatos reference](https://github.com/Porismo/Adynatos/blob/main/docs/reference.md) |
| `inventory` | Proofs of the rules and two-rule compositions in the theorem catalogue |
| `engine`, `lean`, the root scripts and tests | Code that only this research used |

Every path outside `heldout` and `known` is the one the file had in Adynatos at `64bae31`.

## Check the proofs

Check out the pinned commit of Adynatos inside this repository, as CI does, and install its toolchain:

```sh
git clone https://github.com/Porismo/Adynatos-research.git
cd Adynatos-research
git clone https://github.com/Porismo/Adynatos.git adynatos
git -C adynatos checkout 64bae31489fcd4b2dfae9e50d8862ff13e0fbfbf
(cd adynatos && .github/scripts/install_lean.sh && lake exe cache get)
```

Replay every saved export with Nanoda, or also rebuild each proof batch from its Lean sources:

```sh
cd adynatos
lake env python3 -BS ../.github/scripts/replay.py .
lake env python3 -BS ../.github/scripts/replay.py . --rebuild
```

## Rerun the research

These files sat beside the engine at `64bae31`. To rerun a script or a test, run it in that checkout of Adynatos, where every path above still exists:

```sh
cd adynatos
lake env python3 -BS -m unittest test_tower_bounds
```

Twelve test files that stayed in Adynatos lost 24 methods that used this research. That checkout still has them.

## License

[MIT](LICENSE), as for Adynatos.

## Citation

If you use these results, cite Adynatos. [CITATION.cff](CITATION.cff) names the commit they come from.
