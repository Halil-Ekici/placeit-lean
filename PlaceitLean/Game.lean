import PlaceitLean.Recursion

/-!
# PlaceIt: the game defined from its rules

Here the game is defined by its rules, with no recursion trick:

* At each step one of the numbers `1, …, A` that has not arrived yet arrives, each with equal
  probability.
* The player sees the number and at once puts it into an empty box; it cannot be moved later.
* After `B` arrivals all boxes are full. The player wins if the boxes are strictly increasing
  from left to right.

`value A k bs used` is the winning probability of a player who plays optimally for the
remaining `k` steps (expectation over the next number, best box for each number).
`winProb A B` is the value of the game started from `B` empty boxes. The definition takes
exponential time, so it is only evaluated for small `A`.

That `P A B` from `PlaceitLean.Recursion` equals this game value (the first number splits the
game into two smaller copies of the game; see `PlaceitLean.Recursion`) is proved in Lean for all
`A` and `B`: `Game.winProb_eq_P` in `PlaceitLean.GameRecursion`. The check by computation for
`1 ≤ B ≤ A ≤ 6` in this file (`winProb_eq_P_small`) does not use that proof.
-/

namespace PlaceIt.Game

/-- The boxes: each box is empty (`none`) or holds a number (`some x`). -/
abbrev Boxes := List (Option ℕ)

/-- Are all boxes full and strictly increasing from left to right? -/
def isWin : Boxes → Bool
  | [] => true
  | [some _] => true
  | some x :: some y :: rest => x < y && isWin (some y :: rest)
  | _ => false

/-- Indices of the empty boxes. -/
def emptyIdx (bs : Boxes) : List ℕ :=
  (List.range bs.length).filter (fun i => bs.getD i none = none)

/-- Optimal winning probability with `k` steps left. `used`: the numbers that have arrived. -/
def value (A : ℕ) : ℕ → Boxes → List ℕ → ℚ
  | 0, bs, _ => if isWin bs then 1 else 0
  | k + 1, bs, used =>
    let avail := (List.range' 1 A).filter (fun x => x ∉ used)
    (1 / (avail.length : ℚ)) *
      (avail.map fun x =>
        listMax ((emptyIdx bs).map fun i => value A k (bs.set i (some x)) (x :: used))).sum

/-- Optimal winning probability with numbers `1, …, A` and `B` empty boxes. -/
def winProb (A B : ℕ) : ℚ := value A B (List.replicate B none) []

set_option linter.style.native false in
/-- Checked by computation: for `A ≤ 6` the game value equals `P A B` from the recursion.
(`native_decide` trusts compiled code as well as the kernel.) -/
theorem winProb_eq_Pfast_small :
    ∀ A, A ≤ 6 → ∀ B, B ≤ A → 1 ≤ B → winProb A B = Pfast A B := by
  native_decide

theorem winProb_eq_P_small (A B : ℕ) (hA : A ≤ 6) (hB1 : 1 ≤ B) (hB : B ≤ A) :
    winProb A B = P A B := by
  rw [← Pfast_eq]; exact winProb_eq_Pfast_small A hA B hB hB1

end PlaceIt.Game
