import PlaceitLean.Problem

/-!
# PlaceIt: finite facts checked in Lean

All of these are genuine theorems about the definitions of `V` and `P`. The computation runs on
the table, which `Vfast_eq` ties to the definition.

* `decide +kernel`: evaluated by the Lean kernel; the most trustworthy method.
* `native_decide`: evaluated by compiled code. Faster, but it also trusts the Lean compiler
  (each use adds an axiom asserting the computed result; see `#print axioms`). Used for the
  larger rows (`A = 20, 30, 48`: sets and bounds) and the Beatty check; theorems built from
  these depend on the same axiom.
-/

namespace PlaceIt

/-- `IsHardest`, written with a precomputed table `t`. -/
def IsHardestIn (t : List (List ℚ)) (A B : ℕ) : Prop :=
  ∀ B' ∈ Finset.Icc 1 A, look t A B / (Nat.choose A B : ℚ) ≤ look t A B' / (Nat.choose A B' : ℚ)

instance (t : List (List ℚ)) (A : ℕ) : DecidablePred (IsHardestIn t A) := fun _ => by
  unfold IsHardestIn; infer_instance

/-- `hardest A`, computed from one table that is built once. -/
def hardestFast (A : ℕ) : Finset ℕ :=
  let t := table (A + 1)
  (Finset.Icc 1 A).filter (IsHardestIn t A)

/-- `hardest` equals its fast form. -/
theorem hardest_eq_fast (A : ℕ) : hardest A = hardestFast A := by
  unfold hardest hardestFast
  apply Finset.filter_congr
  intro B _
  unfold IsHardest IsHardestIn
  simp only [← Pfast_eq]
  exact Iff.rfl

/-! ## Small values quoted in the research note -/

theorem V_two_one : V 2 1 = 2 := by rw [← Vfast_eq]; decide +kernel
theorem V_three_two : V 3 2 = 5 / 2 := by rw [← Vfast_eq]; decide +kernel
theorem V_seven_six : V 7 6 = 11 / 3 := by rw [← Vfast_eq]; decide +kernel

theorem P_six : P 6 1 = 1 ∧ P 6 2 = 4 / 5 ∧ P 6 3 = 19 / 30 := by
  simp only [← Pfast_eq]; decide +kernel

/-- The rows are not log-convex: `P(6,2)² > P(6,1)·P(6,3)`. -/
theorem P_six_not_logConvex : P 6 1 * P 6 3 < P 6 2 ^ 2 := by
  simp only [← Pfast_eq]; decide +kernel

/-! ## Hardest box counts (the table in the note) -/

theorem hardest_three : hardest 3 = {2} ∧ P 3 2 = 5 / 6 := by
  rw [hardest_eq_fast, ← Pfast_eq]; decide +kernel

theorem hardest_five : hardest 5 = {4} ∧ P 5 4 = 13 / 20 := by
  rw [hardest_eq_fast, ← Pfast_eq]; decide +kernel

theorem hardest_ten : hardest 10 = {7} ∧ P 10 7 = 13103 / 50400 := by
  rw [hardest_eq_fast, ← Pfast_eq]; decide +kernel

set_option linter.style.native false in
theorem hardest_twenty : hardest 20 = {14} := by
  rw [hardest_eq_fast]; native_decide

set_option linter.style.native false in
theorem hardest_thirty : hardest 30 = {21} := by
  rw [hardest_eq_fast]; native_decide

set_option linter.style.native false in
theorem hardest_fortyEight : hardest 48 = {33} := by
  rw [hardest_eq_fast]; native_decide

set_option linter.style.native false in
/-- `P(20, 14) = 0.03136079…`. -/
theorem P_twenty_bounds :
    (3136079 : ℚ) / 10 ^ 8 < P 20 14 ∧ P 20 14 < 3136080 / 10 ^ 8 := by
  rw [← Pfast_eq]; native_decide

set_option linter.style.native false in
/-- `P(30, 21) = 0.00334590…`. -/
theorem P_thirty_bounds :
    (334590 : ℚ) / 10 ^ 8 < P 30 21 ∧ P 30 21 < 334591 / 10 ^ 8 := by
  rw [← Pfast_eq]; native_decide

set_option linter.style.native false in
/-- `P(48, 33) = 5.23821… · 10⁻⁵`. -/
theorem P_fortyEight_bounds :
    (523821 : ℚ) / 10 ^ 10 < P 48 33 ∧ P 48 33 < 523822 / 10 ^ 10 := by
  rw [← Pfast_eq]; native_decide

/-! ## Beatty form (the finite part of Open Problem 5)

For `10 ≤ n ≤ 48` the hardest box count is unique and equals `⌊c n + d⌋` with the exact
rationals `c = 0.69141956`, `d = 0.6331`. The note's Open Problem 5 asks whether the hardest
box count is `⌊c n + d⌋` for all `n ≥ 10`, with `c` the limit ratio and `d ≈ 0.6331`; that is
open, and numerically it holds for `10 ≤ n ≤ 6000`. -/

set_option linter.style.native false in
theorem beatty_small_fast :
    ∀ n, 10 ≤ n → n ≤ 48 →
      hardestFast n = {⌊(69141956 : ℚ) / 10 ^ 8 * n + 6331 / 10 ^ 4⌋₊} := by
  native_decide

theorem beatty_small (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 48) :
    hardest n = {⌊(69141956 : ℚ) / 10 ^ 8 * n + 6331 / 10 ^ 4⌋₊} := by
  rw [hardest_eq_fast]; exact beatty_small_fast n h1 h2

end PlaceIt
