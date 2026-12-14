# The hardest number of boxes in PlaceIt: a one-page summary

Halil İbrahim Ekici, 14 December 2026

**Status: an open question with a conjecture.** This page gives the question, the conjecture and the evidence. Longer documents are linked at the end.

## The game

`B` numbers drawn uniformly at random without replacement from `1, …, A` arrive one at a time. Each number must be put at once, and for good, into an empty one of `B` boxes in a row. You win if the boxes end up in increasing order. `P(A, B)` is the winning probability under optimal play. For example `P(3, 2) = 5/6`. The game was analysed by Ruiz Cuevas, Chock and Subercaseaux [1].

## The question

Take 100 numbers. With 100 boxes the game is trivial: every number from 1 to 100 arrives, and number `k` goes into box `k`. With one box it is trivial too: whatever arrives fits. In between you can lose, so some number of boxes must be the hardest. For 100 numbers it is 69 boxes, where even the best play wins only about twice in ten billion games.

In general, let `B*(A)` be a box count that minimises `P(A, B)` for the given `A`.

> **Question.** Does `B*(A)/A` converge as `A → ∞`?

## The conjecture

> **Conjecture.** `B*(A)/A` converges, and the limit is `c ≈ 0.69142`.

In words: the game is hardest when there are about 69 % as many boxes as numbers. No closed form for `c` is known; `ln 2 ≈ 0.69315` is ruled out by the certified interval below.

## Evidence

| `A` | `B*(A)` | `B*(A)/A` | `min P` | How it was checked |
|---|---|---|---|---|
| 3 | 2 | 0.667 | 5/6 | Lean |
| 10 | 7 | 0.700 | 0.25998 | Lean |
| 20 | 14 | 0.700 | 0.031361 | Lean |
| 48 | 33 | 0.6875 | 5.2382·10⁻⁵ | Lean |
| 100 | 69 | 0.690 | 2.3413·10⁻¹⁰ | exact rational arithmetic ([script](../scripts/hardest_boxes.py)) |
| 999 | 691 | 0.6917 | 4.61·10⁻¹⁰⁵ | floating point |
| 6000 | 4149 | 0.69150 | | outward-rounded tables in the research archive |
| 9500 | 6569 | 0.69147 | | outward-rounded tables in the research archive |

- For every `3 ≤ A ≤ 100` the hardest box count is unique (exact arithmetic, same script).
- For every `10 ≤ A ≤ 6000`, `B*(A) = ⌊0.6914194·A + 0.6331⌋` (NUMERICAL). This floor pattern is an observation on a finite range. It is not part of the conjecture.
- The smallest winning probability decays exponentially: `min_B P(A, B) ≈ √(2πc(1−c)A) · e^{m(A+1)}` with `m ≈ −0.24384` (NUMERICAL; the ratio of the two sides is 1.0001 at `A = 2000`).

## What is established

Status labels are those of [progress.md](progress.md). The results below were developed through close human–AI collaboration and have not yet been vetted by an independent domain expert.

- **PROVED.** For a fixed number of boxes, more numbers never help: `P(A+1, B) ≤ P(A, B)`.
- **PROVED.** `B*(A)/A` approaches the set `M` of minimisers of one limiting function, so every limit point lies in `M`.
- **CERTIFICATE.** `M ⊂ (0.690848, 0.691988)`. Hence every limit point of `B*(A)/A` lies in this interval.
- **LEAN.** If `M` is a single point, the limit exists.

**Open:** whether `M` is a single point. That is the missing step.

## Authorship and AI use

Research question, direction and review: Halil İbrahim Ekici. The mathematics was developed through close human–AI collaboration, combining the author's direction, framing and iterative review with AI-assisted derivations, and has not yet been vetted by an independent domain expert. The author found no treatment of this question in [1] or elsewhere; that is not a complete literature search.

## Record

This repository has been public since 28 November 2026 (see its git history). Release v1.0 was archived at Zenodo on 14 December 2026: [doi:10.5281/zenodo.25206797](https://doi.org/10.5281/zenodo.25206797). The DOI for all versions is [10.5281/zenodo.25206796](https://doi.org/10.5281/zenodo.25206796).

## Read more

- [problem.md](problem.md): the game, the question and the exact recursion.
- [progress.md](progress.md): what is proved, certified, conditional or numerical, and where the work is stuck.
- [research-note.md](research-note.md): the full research note.

[1] P. Ruiz Cuevas, C. Chock, B. Subercaseaux, *A Mathematical Analysis of PlaceIt: A Game of Perfect Online Sorting*, Computers and Games 2024, LNCS 15550, Springer 2025, pp. 185–196, [doi:10.1007/978-3-031-86585-5_15](https://doi.org/10.1007/978-3-031-86585-5_15).
