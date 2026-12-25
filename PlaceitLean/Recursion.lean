import Mathlib

/-!
# PlaceIt: the exact recursion

`V n b` is the scaled optimal value of the game with `n` values and `b` boxes:
`V n b = C(n, b) · P(n, b)`.

If the first arrival is the value `x + 1` (`x ∈ {0, …, n-1}`), the remaining values split into
`x` smaller and `n-1-x` larger ones. If the player puts it in box `j+1` from the left, a win
needs exactly `j` of the later arrivals to be smaller and `b-1-j` to be larger. The probability
of that split gives the binomial factors absorbed into `V`; given the split, the arrival orders
on the two sides are independent and uniform, so each side is a smaller copy of the game. Hence

  `b · V n b = ∑_{x} max_{0 ≤ j ≤ b-1} V x j · V (n-1-x) (b-1-j)`   (`b ≥ 1`).

The game itself is defined directly from its rules in `PlaceitLean.Game`. That this recursion
gives the game value is proved in Lean for all `A` and `B`: `Game.winProb_eq_P` in
`PlaceitLean.GameRecursion`.
-/

namespace PlaceIt

/-- The largest element of a list of rationals (0 for the empty list). All values used here
are nonnegative, so starting from 0 does not change the maximum. -/
def listMax (l : List ℚ) : ℚ := l.foldl max 0

/-- The readable (specification) definition of the recursion.
`V n 0 = 1`; `V n b = 0` for `b > n`. -/
def V : ℕ → ℕ → ℚ
  | _, 0 => 1
  | n, b + 1 =>
    if h : n < b + 1 then 0
    else
      (1 / ((b : ℚ) + 1)) *
        ∑ x : Fin n, listMax ((List.range (b + 1)).map
          (fun j => V x j * V (n - 1 - x) (b - j)))
termination_by n => n
decreasing_by
  · exact x.isLt
  · omega

/-- `P n b = V n b / C(n, b)`: the optimal winning probability with `n` values and `b` boxes. -/
def P (n b : ℕ) : ℚ := V n b / (Nat.choose n b : ℚ)

/-! ## Fast (tabulated) computation

Evaluating `V` directly takes exponential time. The table below computes the same recursion
row by row. `Vfast_eq` (below) proves that the two agree for every `n, b`, so finite
computations with the table are genuine theorems about `V`. -/

/-- Reads a value from the earlier rows `rows`. -/
def look (rows : List (List ℚ)) (a j : ℕ) : ℚ :=
  if j = 0 then 1 else ((rows.getD a []).getD j 0)

/-- Computes row `n = rows.length`, i.e. the entries `b = 0, …, n`. -/
def nextRow (rows : List (List ℚ)) : List ℚ :=
  let n := rows.length
  (List.range (n + 1)).map fun b =>
    match b with
    | 0 => 1
    | b + 1 =>
      (1 / ((b : ℚ) + 1)) *
        ((List.range n).map fun x =>
          listMax ((List.range (b + 1)).map
            (fun j => look rows x j * look rows (n - 1 - x) (b - j)))).sum

/-- The first `n` rows: `table n = [row 0, …, row n-1]`. -/
def table : ℕ → List (List ℚ)
  | 0 => []
  | n + 1 => table n ++ [nextRow (table n)]

/-- The value read from the table. -/
def Vfast (n b : ℕ) : ℚ := look (table (n + 1)) n b

/-- The winning probability read from the table. -/
def Pfast (n b : ℕ) : ℚ := Vfast n b / (Nat.choose n b : ℚ)

end PlaceIt

namespace PlaceIt

theorem table_length : ∀ n, (table n).length = n
  | 0 => rfl
  | n + 1 => by simp [table, table_length n]

theorem table_getD (n a : ℕ) (h : a < n) : (table n).getD a [] = nextRow (table a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [table]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [List.getD_append _ _ _ _ (by rw [table_length]; exact h)]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [table_length])]
      simp [table_length]

theorem sum_fin_eq_list (n : ℕ) (f : ℕ → ℚ) :
    ∑ x : Fin n, f x = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp

theorem V_zero (n : ℕ) : V n 0 = 1 := by unfold V; rfl

theorem V_succ (n b : ℕ) : V n (b + 1) =
    if n < b + 1 then 0 else
      (1 / ((b : ℚ) + 1)) *
        ∑ x : Fin n, listMax ((List.range (b + 1)).map
          (fun j => V x j * V (n - 1 - x) (b - j))) := by
  rw [V]; simp only [dite_eq_ite]

theorem nextRow_table (a : ℕ) : ∀ b, (nextRow (table a)).getD b 0 = V a b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  have hlook : ∀ c < a, ∀ j, look (table a) c j = V c j := by
    intro c hc j
    unfold look
    split_ifs with hj
    · subst hj; exact (V_zero c).symm
    · rw [table_getD a c hc, ih c hc j]
  intro b
  rw [List.getD_eq_getElem?_getD]
  simp only [nextRow, table_length, List.getElem?_map]
  rcases b with _ | k
  · simp [V_zero]
  · rw [V_succ]
    by_cases hk : k + 1 < a + 1
    · have ha : ¬ a < k + 1 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha), List.getElem?_range hk,
        Option.map_some, Option.getD_some]
      dsimp only
      congr 1
      rw [sum_fin_eq_list a (fun x => listMax ((List.range (k + 1)).map
          (fun j => V x j * V (a - 1 - x) (k - j))))]
      congr 1
      apply List.map_congr_left
      intro x hx
      rw [List.mem_range] at hx
      congr 1
      apply List.map_congr_left
      intro j _
      rw [hlook x hx, hlook (a - 1 - x) (by omega)]
    · have ha : a < k + 1 := by omega
      simp [hk, ha]

/-- **The fast table equals the recursion** for every `n, b`. -/
theorem Vfast_eq (n b : ℕ) : Vfast n b = V n b := by
  unfold Vfast look
  split_ifs with hb
  · subst hb; exact (V_zero n).symm
  · simp only [table]
    rw [List.getD_append_right _ _ _ _ (by rw [table_length])]
    simp only [table_length, Nat.sub_self, List.getD_cons_zero]
    exact nextRow_table n b


/-- The tabulated probability equals the defined one. -/
theorem Pfast_eq (n b : ℕ) : Pfast n b = P n b := by
  unfold Pfast P; rw [Vfast_eq]

end PlaceIt
