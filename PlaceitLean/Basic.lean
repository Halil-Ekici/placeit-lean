import PlaceitLean.Recursion

/-!
# PlaceIt: basic facts on `listMax` and on `V`

This file is the common base of the later proofs. It contains no new definitions.

* **`listMax`.** `listMax l = l.foldl max 0` is the largest entry of `l`, or `0` if that is
  larger. The key step is `foldl_max_eq`: for a seed `c ≥ 0`, `l.foldl max c = max c (listMax l)`.
  From it follow the equations for `[]`, `a :: l` and `l₁ ++ l₂`, and then, by induction on the
  list, the order facts (`le_listMax`, `listMax_le`, …), monotonicity, scaling by a nonnegative
  constant, and the bound by the sum for nonnegative entries.
* **`V`.** `V n b = 0` for `n < b` (`V_eq_zero_of_lt`), `V n b ≥ 0` (`V_nonneg`), and the
  recursion of `PlaceitLean.Recursion` written as one equation for all `n` and `b`:

    `b · V n b = ∑_{x < n} max_{j < b} V x j · V (n-1-x) (b-1-j)`   (`V_rec`).

  For `b = 0` both sides are `0`. For `n < b` the left side is `0`, and so is every product on
  the right, because `x < j` or `n-1-x < b-1-j`. Otherwise it is `V_succ` multiplied by `b`.
-/

namespace PlaceIt

/-! ## `listMax` -/

/-- `foldl max` never goes below its seed. -/
theorem le_foldl_max (l : List ℚ) (c : ℚ) : c ≤ l.foldl max c := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left c a).trans (ih (max c a))

/-- The empty list has maximum `0`. -/
@[simp]
theorem listMax_nil : listMax [] = 0 := rfl

/-- `listMax` is nonnegative (the seed of the fold is `0`). -/
theorem listMax_nonneg (l : List ℚ) : 0 ≤ listMax l := le_foldl_max l 0

/-- With a nonnegative seed `c`, the fold is the maximum of `c` and `listMax l`. -/
theorem foldl_max_eq (l : List ℚ) (c : ℚ) (hc : 0 ≤ c) :
    l.foldl max c = max c (listMax l) := by
  induction l generalizing c with
  | nil => exact (max_eq_left hc).symm
  | cons a l ih =>
    have h1 : (a :: l).foldl max c = l.foldl max (max c a) := rfl
    have h2 : listMax (a :: l) = l.foldl max (max 0 a) := rfl
    rw [h1, h2, ih _ (le_max_of_le_left hc), ih _ (le_max_left _ _), max_assoc, max_assoc,
      ← max_assoc c 0, max_eq_left hc]

/-- The maximum of `a :: l`. -/
@[simp]
theorem listMax_cons (a : ℚ) (l : List ℚ) : listMax (a :: l) = max a (listMax l) := by
  have h : listMax (a :: l) = l.foldl max (max 0 a) := rfl
  rw [h, foldl_max_eq l _ (le_max_left _ _), max_assoc,
    max_eq_right (le_max_of_le_right (listMax_nonneg l))]

/-- The maximum of a concatenation. -/
theorem listMax_append (l₁ l₂ : List ℚ) :
    listMax (l₁ ++ l₂) = max (listMax l₁) (listMax l₂) := by
  have h : listMax (l₁ ++ l₂) = l₂.foldl max (listMax l₁) := List.foldl_append
  rw [h, foldl_max_eq l₂ _ (listMax_nonneg l₁)]

/-- Every entry is at most the maximum. -/
theorem le_listMax {l : List ℚ} {a : ℚ} (h : a ∈ l) : a ≤ listMax l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [listMax_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

/-- A nonnegative upper bound of all entries bounds the maximum. -/
theorem listMax_le {l : List ℚ} {c : ℚ} (hc : 0 ≤ c) (h : ∀ a ∈ l, a ≤ c) :
    listMax l ≤ c := by
  induction l with
  | nil => exact hc
  | cons b l ih =>
    rw [listMax_cons]
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem b ha))

/-- If no entry is positive, the maximum is the seed `0`. -/
theorem listMax_eq_zero {l : List ℚ} (h : ∀ a ∈ l, a ≤ 0) : listMax l = 0 :=
  le_antisymm (listMax_le le_rfl h) (listMax_nonneg l)

/-- The maximum is attained, or it is the seed `0`. -/
theorem listMax_mem_or_eq_zero (l : List ℚ) : listMax l ∈ l ∨ listMax l = 0 := by
  induction l with
  | nil => exact Or.inr rfl
  | cons b l ih =>
    rw [listMax_cons]
    rcases le_total b (listMax l) with h | h
    · rw [max_eq_right h]
      rcases ih with ih | ih
      · exact Or.inl (List.mem_cons_of_mem b ih)
      · exact Or.inr ih
    · rw [max_eq_left h]
      exact Or.inl List.mem_cons_self

/-- The maximum is monotone in the entries. -/
theorem listMax_map_mono {α : Type*} (l : List α) {f g : α → ℚ}
    (h : ∀ i ∈ l, f i ≤ g i) : listMax (l.map f) ≤ listMax (l.map g) := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, listMax_cons, listMax_cons]
    exact max_le_max (h i List.mem_cons_self) (ih fun k hk => h k (List.mem_cons_of_mem i hk))

/-- A nonnegative factor on the right can be taken out of the maximum. -/
theorem listMax_map_mul_right {α : Type*} (l : List α) (f : α → ℚ) {c : ℚ}
    (hc : 0 ≤ c) : listMax (l.map fun i => f i * c) = listMax (l.map f) * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, listMax_cons, listMax_cons, ih,
      max_mul_of_nonneg _ _ hc]

/-- A nonnegative factor on the left can be taken out of the maximum. -/
theorem listMax_map_mul_left {α : Type*} (l : List α) (f : α → ℚ) {c : ℚ}
    (hc : 0 ≤ c) : listMax (l.map fun i => c * f i) = c * listMax (l.map f) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, listMax_cons, listMax_cons, ih,
      mul_max_of_nonneg _ _ hc]

/-- A nonnegative divisor can be taken out of the maximum (in Lean `x / 0 = 0`). -/
theorem listMax_map_div_right {α : Type*} (l : List α) (f : α → ℚ) {c : ℚ}
    (hc : 0 ≤ c) : listMax (l.map fun i => f i / c) = listMax (l.map f) / c := by
  simp only [div_eq_mul_inv]
  exact listMax_map_mul_right l f (inv_nonneg.mpr hc)

/-- For nonnegative entries the maximum is at most the sum. -/
theorem listMax_map_le_sum {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ i ∈ l, 0 ≤ f i) : listMax (l.map f) ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have hl : ∀ k ∈ l, 0 ≤ f k := fun k hk => hf k (List.mem_cons_of_mem i hk)
    have hs : 0 ≤ (l.map f).sum := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact hl k hk
    rw [List.map_cons, List.sum_cons, listMax_cons]
    exact max_le (le_add_of_nonneg_right hs)
      ((ih hl).trans (le_add_of_nonneg_left (hf i List.mem_cons_self)))

/-! ## Basic facts on `V` -/

/-- `V n b = 0` above the diagonal. -/
theorem V_eq_zero_of_lt {n b : ℕ} (h : n < b) : V n b = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [V_succ, ite_eq_left h]

/-- `V` is nonnegative: each value is `1`, `0`, or a positive factor times a sum of maxima. -/
theorem V_nonneg (n b : ℕ) : 0 ≤ V n b := by
  rcases b with _ | b
  · rw [V_zero]
    exact zero_le_one
  · rw [V_succ]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => listMax_nonneg _)

/-- The recursion of the research note (§1) as an equation, for all `n` and `b`:
`b · V(n,b) = Σ_{x<n} max_{j<b} V(x,j) · V(n−1−x, b−1−j)`. -/
theorem V_rec (n b : ℕ) :
    (b : ℚ) * V n b = ∑ x ∈ Finset.range n,
      listMax ((List.range b).map fun j => V x j * V (n - 1 - x) (b - 1 - j)) := by
  rcases b with _ | b
  · simp
  · rw [V_succ]
    split_ifs with h
    · rw [mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      apply listMax_eq_zero
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hj
      by_cases hxj : x < j
      · rw [V_eq_zero_of_lt hxj, zero_mul]
      · rw [V_eq_zero_of_lt (show n - 1 - x < b + 1 - 1 - j by omega), mul_zero]
    · rw [Nat.cast_succ, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul,
        Fin.sum_univ_eq_sum_range (fun x => listMax ((List.range (b + 1)).map
          (fun j => V x j * V (n - 1 - x) (b - j)))) n]
      simp only [Nat.add_sub_cancel]

end PlaceIt
