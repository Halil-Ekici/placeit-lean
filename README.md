# placeit-lean

The hardest box ratio in the PlaceIt game: the problem, the progress so far, and a Lean 4 formalization.

**Status: the main question is open.** This repository states it exactly, records what has been proved, and proves part of it in Lean: the finite facts and, since 25 December 2026, that the recursion is correct for the game, that the limiting function exists, and that the hardest ratio approaches its set of minimizers.

## In one paragraph

`B` numbers drawn uniformly at random without replacement from `1, …, A` arrive one by one, and each must go at once into one of `B` boxes in a row; you win if the boxes end up increasing. `P(A, B)` is the best winning probability. For each `A`, some box count `B*(A)` makes the game hardest. Does `B*(A)/A` converge? Numerically it tends to about `0.69141956`. The research archive proves (on paper; not yet vetted by an independent domain expert) that the ratio approaches the set `M` of minimizers of a limiting function; this is now also a Lean theorem. A certified computation, done outside Lean, puts `M` inside `(0.690848, 0.691988)`. If `M` is a single point, the limit exists; Lean proves this step too. Whether `M` is a single point is the open problem.

## Read

- [docs/summary.md](docs/summary.md): one page with the question, the conjecture and the evidence. Start here.
- [docs/problem.md](docs/problem.md): the game, an example, the question and the exact recursion.
- [docs/progress.md](docs/progress.md): what is proved, certified, conditional or only numerical, what fails, where the work is stuck, and what Lean checks.
- [docs/definition-audit.md](docs/definition-audit.md): every Lean definition and main theorem next to the research note, with what matches and what differs.
- [docs/research-note.md](docs/research-note.md): the research note (English, with status labels on every claim).
- [docs/reviews/](docs/reviews/): AI referee reports on the research note and on this repository.

## Lean

| File | Contents |
|---|---|
| `PlaceitLean/Recursion.lean` | the recursion `V`, the probability `P`, a fast table and the proof `Vfast_eq` that it equals `V` |
| `PlaceitLean/Game.lean` | the game defined directly from its rules, checked against `P` for `A ≤ 6` |
| `PlaceitLean/Problem.lean` | hardest box counts `hardest` and the main question `MainQuestion` |
| `PlaceitLean/Progress.lean` | the main research results as exact `Prop`s, and the proved reduction `limit_of_uniqueness` |
| `PlaceitLean/Checks.lean` | finite facts from the note: small values, hardest box counts up to `A = 48`, the Beatty pattern for `10 ≤ n ≤ 48` |
| `PlaceitLean/Basic.lean` | lemmas on the list maximum; `V ≥ 0`, `V(n,b) = 0` for `b > n`, and the recursion as one equation (`V_rec`) |
| `PlaceitLean/GameRecursion.lean` | the recursion gives the game value for all `A`, `B` (`Game.winProb_eq_P`), so the two forms of the main question agree |
| `PlaceitLean/Inequalities.lean` | `V(n,n) = 1`, `V(n,1) = n`, the two cut inequalities (`cut_lower`, `cut_upper`), `V ≤ C(n,b)`, `P ≤ 1`, and `P > 0` for `b ≤ n` |
| `PlaceitLean/Entropy.lean` | `C(n,k) ≤ exp(n·H(k/n)) ≤ (n+1)·C(n,k)` for the binary entropy `H` |
| `PlaceitLean/UniformLimit.lean` | an abstract uniform-limit theorem for families that behave like `(1/n) log V(n, ⌊nt⌋)` |
| `PlaceitLean/ShapeBounds.lean` | the bounds on `(1/n) log V(n, ⌊nt⌋)` that this theorem needs |
| `PlaceitLean/ShapeLimit.lean` | the shape function `shape` and the shape limit (`shapeLimit_shape`); every shape limit is continuous on `[0,1]` with `0 ≤ g ≤ H` |
| `PlaceitLean/Localization.lean` | localization for a shape limit that is continuous on `[0,1]` |
| `PlaceitLean/Concavity.lean` | concavity of a shape limit that is continuous on `[0,1]` |
| `PlaceitLean/Results.lean` | the same results without the continuity hypothesis (`localization_of_shapeLimit`, `ShapeLimit.concaveOn`) and the reduction to uniqueness (`mainQuestion_of_uniqueness_shape`) |

There is no `sorry` in the project.

- **Proved in Lean:** the finite facts of `Checks.lean`; the recursion gives the game value for all `A`, `B`; the cut inequalities; the shape limit exists, and it is continuous and concave on `[0,1]` with `0 ≤ g ≤ H`; localization (the hardest ratio approaches `M`); and the reduction: if `M` is a single point, the main question has a positive answer, for the recursion and for the game.
- **Stated in Lean, not proved:** the certified interval (`CertifiedInterval`; a computer certificate outside Lean), uniqueness (`Uniqueness`; the open problem) and the main question (`MainQuestion`, `MainQuestionGame`; open). Each is a `def … : Prop`.
- **Not in Lean:** the error rate of the shape limit and the other paper results; they are described only in the docs.

A Lean proof shows that the Lean statement holds. Whether the Lean statements say what the research note says is recorded in [docs/definition-audit.md](docs/definition-audit.md), which has been checked by AI models only.

Some finite checks use `native_decide`, which trusts Lean's compiler as well as its kernel (each use adds an axiom, visible with `#print axioms`). Smaller checks use `decide +kernel`, which trusts only the kernel. The table in [docs/progress.md](docs/progress.md#7-what-is-checked-in-lean) lists the method for each finite check. The ten files after `Checks.lean` in the table above do not use `native_decide`.

### Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain` and Mathlib in `lakefile.toml`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Credits and AI use

Research question, direction and review: Halil İbrahim Ekici. The mathematics was developed through close human–AI collaboration, combining the author's direction, framing and iterative review with AI-assisted derivations (GPT-6.2 Astra, Claude Opus 5.5, Gemini); the certificates, the code in the research archive and the Lean code here were written in the same way. The Lean proofs added on 25 December 2026 (the ten files after `Checks.lean` in the table above) were written by Claude Opus 5.5 sessions coordinated by Claude Fable 5.2 and are checked by the Lean kernel. Cross-checks were run by AI models. No result has yet been vetted by an independent domain expert; for that reason every claim carries a status label.

Game reference: P. Ruiz Cuevas, C. Chock, B. Subercaseaux, *A Mathematical Analysis of PlaceIt: A Game of Perfect Online Sorting*, Computers and Games 2024, Springer 2025, [doi:10.1007/978-3-031-86585-5_15](https://doi.org/10.1007/978-3-031-86585-5_15).

## Cite

Halil İbrahim Ekici, *The hardest number of boxes in the online sorting game PlaceIt: question, conjecture, certified bounds and a Lean 4 formalization*, Zenodo, 2026, [doi:10.5281/zenodo.25206796](https://doi.org/10.5281/zenodo.25206796) (all versions; v1.0 is [10.5281/zenodo.25206797](https://doi.org/10.5281/zenodo.25206797)).

## License

Copyright 2026 Halil İbrahim Ekici. Licensed under the [Apache License 2.0](LICENSE).
