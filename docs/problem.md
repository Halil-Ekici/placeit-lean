# The problem: the hardest box ratio in PlaceIt

## The game

PlaceIt is a one-player game of online sorting.

1. Fix two numbers `A` and `B` with `1 ≤ B ≤ A`.
2. There are `B` empty boxes in a row.
3. The numbers `1, …, A` are shuffled uniformly at random. The first `B` of them arrive one at a time.
4. When a number arrives, you see it and must put it into an empty box at once. You cannot move it later, and you do not know which numbers will come next.
5. After `B` numbers all boxes are full. You win if the boxes read in increasing order from left to right (the numbers are distinct, so this means strictly increasing).

`P(A, B)` is the probability of winning when you play as well as possible.

### A small example

Take `A = 3`, `B = 2`. Suppose the first number is `2`. Say you put it on the left. The second number is `1` or `3` with equal probability. If it is `3` you win; if it is `1` you lose. Putting `2` on the right gives the same `1/2` by symmetry, so `1/2` is the best you can do after a `2`. If the first number is `1` you put it on the left and always win; if it is `3` you put it on the right and always win. So

`P(3, 2) = (1/3)·1 + (1/3)·(1/2) + (1/3)·1 = 5/6`.

### Which box count is hardest?

For fixed `A`, one box is easy (it always wins), and `B = A` is easy too (number `k` goes into box `k`). For `A ≥ 3` the game is hardest somewhere in between. The **hardest box counts** are

`S_A = { B : P(A, B) is smallest among 1 ≤ B ≤ A }`.

| A | S_A | min P | B*/A |
|---|---|---|---|
| 3 | {2} | 5/6 | 0.667 |
| 5 | {4} | 13/20 | 0.800 |
| 10 | {7} | 13103/50400 ≈ 0.25998 | 0.700 |
| 20 | {14} | 0.03136079… | 0.700 |
| 30 | {21} | 0.00334590… | 0.700 |
| 48 | {33} | 5.23821…·10⁻⁵ | 0.6875 |
| 6000 | {4149} | — | 0.69150 |
| 9500 | {6569} | — | 0.69147 |

For the displayed rows with `A ≤ 48`, Lean proves the sets `S_A` (`PlaceitLean/Checks.lean`). For `A = 3, 5, 10` it also proves the exact minimum; for `A = 20, 30, 48` it proves rational bounds that fix the digits shown before `…` (`P_twenty_bounds`, `P_thirty_bounds`, `P_fortyEight_bounds`). The ratios `B*/A` are rounded. The rows for 6000 and 9500 come from outward-rounded certified tables in the research archive and are not checked in Lean.

## The question

> **Main question.** Let `B*(A)` be any choice of a hardest box count, `B*(A) ∈ S_A`. Does `B*(A)/A` converge as `A → ∞`, to the same limit for every choice?

Numerically the limit looks like `c ≈ 0.69141956`. This is not a proof, and no closed form is known.

The finite game was studied by Ruiz Cuevas, Chock and Subercaseaux ([Computers and Games 2024](https://doi.org/10.1007/978-3-031-86585-5_15)). We found no treatment of this asymptotic question there or elsewhere. That is not a complete literature search.

## The exact recursion

Write `V(n, b) = C(n, b) · P(n, b)`, with `V(n, 0) = 1` and `V(n, b) = 0` for `b > n`. The first number that arrives splits the remaining `n − 1` values into `a` smaller and `d = n − 1 − a` larger ones. If you put it in box `j + 1`, you can only win if exactly `j` of the later arrivals are smaller and `b − 1 − j` are larger; the left `j` boxes take the smaller ones and the right boxes the larger ones. The probability of that split of counts gives the binomial factors that `V` absorbs. Given the split, the order in which the smaller values arrive and the order in which the larger values arrive are independent and uniform, so each side is a smaller copy of the same game. This gives

```
b · V(n, b) = Σ_{a + d = n − 1}  max_{0 ≤ j ≤ b − 1}  V(a, j) · V(d, b − 1 − j)     (b ≥ 1).
```

In Lean (`PlaceitLean/Recursion.lean`) the box count is `b + 1`, the first value is `x + 1` with `x : Fin n`, so `a = x` and `d = n − 1 − x` (the subtraction is exact because `x < n`), and `j` runs over `List.range (b + 1)`.

The recursion is proved on paper. In Lean the game is also defined directly from its rules (`PlaceitLean/Game.lean`), and the two definitions are proved to agree for all `A` and `B` (`Game.winProb_eq_P` in `PlaceitLean/GameRecursion.lean`).

## Where the definitions live in Lean

| Lean name | File | Meaning |
|---|---|---|
| `PlaceIt.V`, `PlaceIt.P` | `Recursion.lean` | the recursion and the winning probability |
| `PlaceIt.Vfast_eq` | `Recursion.lean` | the fast table equals `V` (proved) |
| `PlaceIt.Game.winProb` | `Game.lean` | the game value, defined from the rules |
| `PlaceIt.Game.winProb_eq_P` | `GameRecursion.lean` | the game value equals `P` (proved) |
| `PlaceIt.hardest` | `Problem.lean` | the set `S_A` |
| `PlaceIt.MainQuestion` | `Problem.lean` | the main question (open) |
| `PlaceIt.MainQuestionGame` | `Problem.lean` | the same question stated with `winProb` |
