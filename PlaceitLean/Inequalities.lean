import PlaceitLean.Basic

/-!
# PlaceIt: boundary values, the two cut inequalities, and `0 < P ≤ 1`

The structural facts of the research note (§1 and §2) about the scaled value `V n b`. The note
states the two cut inequalities as PROVED but does not give the proof; here both are proved by
strong induction on the row `n = a + d`, using the recursion `V_rec` of `PlaceitLean.Basic`

  `b · V n b = ∑_{x < n} max_{j < b} V x j · V (n-1-x) (b-1-j)`.

In both proofs the sum over the first arrival `x < a + d` is split into `x < a` (the first
arrival falls into the left block) and `x = a + x'` with `x' < d` (it falls into the right
block), and the induction hypothesis is applied to the block that contains the first arrival.

* **Boundary values.** `V n n = 1` (`V_self`) and `V n 1 = n` (`V_one`).
* **Lower cut.** `V a i · V d j ≤ V (a+d) (i+j)` (`V_mul_le`), hence
  `max_j V a j · V d (b-j) ≤ V (a+d) b` (`cut_lower`) and `1 ≤ V n b` for `b ≤ n`
  (`one_le_V`). In the step the factor `i + j = b` is split as `i` (left block, `V_rec a i`)
  plus `j` (right block, `V_rec d j`).
* **Upper cut.** `V (a+d) b ≤ ∑_j V a j · V d (b-j)` (`cut_upper`). In the step the induction
  hypothesis expands the block that contains the first arrival into a sum; exchanging the sums
  and using `V_rec a j` and `V_rec d (b-j)` gives `∑_j (j + (b-j)) · V a j · V d (b-j)`.
* **Bounds.** With `a = 1` the upper cut gives Pascal's inequality
  `V (n+1) (b+1) ≤ V n b + V n (b+1)`, hence `V n b ≤ C(n,b)` (`V_le_choose`) and
  `0 ≤ P n b ≤ 1` (`P_nonneg`, `P_le_one`), with `0 < P n b` for `b ≤ n` (`P_pos`) and
  `P n 0 = P n n = 1` (`P_zero`, `P_self`).
-/

namespace PlaceIt

open Finset

/-! ## Boundary values -/

/-- `V(n,n) = 1`. -/
theorem V_self (n : ℕ) : V n n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact V_zero 0
  · -- every inner maximum of `V_rec n n` equals `1`: only the entry `j = x` is nonzero
    have hrow : ∀ x ∈ range n,
        listMax ((List.range n).map fun j => V x j * V (n - 1 - x) (n - 1 - j)) = 1 := by
      intro x hx
      rw [mem_range] at hx
      apply le_antisymm
      · apply listMax_le zero_le_one
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        rw [List.mem_range] at hj
        rcases lt_trichotomy j x with hjx | hjx | hjx
        · rw [V_eq_zero_of_lt (show n - 1 - x < n - 1 - j by omega), mul_zero]
          exact zero_le_one
        · rw [hjx, ih x hx, ih (n - 1 - x) (by omega), mul_one]
        · rw [V_eq_zero_of_lt hjx, zero_mul]
          exact zero_le_one
      · have hmem : V x x * V (n - 1 - x) (n - 1 - x) ∈
            (List.range n).map fun j => V x j * V (n - 1 - x) (n - 1 - j) :=
          List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
        have h := le_listMax hmem
        rwa [ih x hx, ih (n - 1 - x) (by omega), mul_one] at h
    have h := V_rec n n
    rw [sum_congr rfl hrow, sum_const, card_range, nsmul_eq_mul] at h
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_left_cancel₀ hn' h

/-- `V(n,1) = n`. -/
theorem V_one (n : ℕ) : V n 1 = n := by
  simpa [V_zero, max_eq_left (zero_le_one : (0 : ℚ) ≤ 1)] using V_rec n 1

/-! ## The lower cut -/

/-- The lower cut inequality for all rows `a + d = N`, by strong induction on `N`. -/
theorem V_mul_le_aux (N : ℕ) :
    ∀ a d i j : ℕ, a + d = N → V a i * V d j ≤ V (a + d) (i + j) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a d i j hN
  rcases Nat.eq_zero_or_pos (i + j) with hb | hb
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [V_zero]
  · -- first arrival in the left block: `x < a`
    have h1 : (i : ℚ) * V a i * V d j ≤ ∑ x ∈ range a,
        listMax ((List.range (i + j)).map fun m => V x m * V (a + d - 1 - x) (i + j - 1 - m)) := by
      rw [V_rec a i, sum_mul]
      refine sum_le_sum fun x hx => ?_
      rw [mem_range] at hx
      rw [← listMax_map_mul_right _ _ (V_nonneg d j)]
      apply listMax_le (listMax_nonneg _)
      intro e he
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
      rw [List.mem_range] at hm
      have hih := ih (a - 1 - x + d) (by omega) (a - 1 - x) d (i - 1 - m) j rfl
      rw [show a - 1 - x + d = a + d - 1 - x by omega,
        show i - 1 - m + j = i + j - 1 - m by omega] at hih
      calc V x m * V (a - 1 - x) (i - 1 - m) * V d j
          = V x m * (V (a - 1 - x) (i - 1 - m) * V d j) := mul_assoc _ _ _
        _ ≤ V x m * V (a + d - 1 - x) (i + j - 1 - m) :=
          mul_le_mul_of_nonneg_left hih (V_nonneg _ _)
        _ ≤ _ := le_listMax (List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩)
    -- first arrival in the right block: `x = a + x'`, `x' < d`
    have h2 : V a i * ((j : ℚ) * V d j) ≤ ∑ x ∈ range d,
        listMax ((List.range (i + j)).map fun m =>
          V (a + x) m * V (a + d - 1 - (a + x)) (i + j - 1 - m)) := by
      rw [V_rec d j, mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [mem_range] at hx
      rw [← listMax_map_mul_left _ _ (V_nonneg a i)]
      apply listMax_le (listMax_nonneg _)
      intro e he
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
      rw [List.mem_range] at hm
      have hih := ih (a + x) (by omega) a x i m rfl
      calc V a i * (V x m * V (d - 1 - x) (j - 1 - m))
          = V a i * V x m * V (d - 1 - x) (j - 1 - m) := (mul_assoc _ _ _).symm
        _ ≤ V (a + x) (i + m) * V (d - 1 - x) (j - 1 - m) :=
          mul_le_mul_of_nonneg_right hih (V_nonneg _ _)
        _ = V (a + x) (i + m) * V (a + d - 1 - (a + x)) (i + j - 1 - (i + m)) := by
          rw [show a + d - 1 - (a + x) = d - 1 - x by omega,
            show i + j - 1 - (i + m) = j - 1 - m by omega]
        _ ≤ _ := le_listMax (List.mem_map.mpr ⟨i + m, List.mem_range.mpr (by omega), rfl⟩)
    have hb' : (0 : ℚ) < ((i + j : ℕ) : ℚ) := by exact_mod_cast hb
    refine le_of_mul_le_mul_left ?_ hb'
    rw [V_rec (a + d) (i + j), sum_range_add]
    calc ((i + j : ℕ) : ℚ) * (V a i * V d j)
        = (i : ℚ) * V a i * V d j + V a i * ((j : ℚ) * V d j) := by push_cast; ring
      _ ≤ _ := add_le_add h1 h2

/-- **Lower cut inequality**, termwise: `V(a,i) · V(d,j) ≤ V(a+d, i+j)`. -/
theorem V_mul_le (a d i j : ℕ) : V a i * V d j ≤ V (a + d) (i + j) :=
  V_mul_le_aux (a + d) a d i j rfl

/-- Lower cut in the form of the research note (§2):
`max_j V(a,j) V(d,b−j) ≤ V(a+d,b)`. -/
theorem cut_lower (a d b : ℕ) :
    listMax ((List.range (b + 1)).map fun j => V a j * V d (b - j)) ≤ V (a + d) b := by
  apply listMax_le (V_nonneg _ _)
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  rw [List.mem_range] at hj
  have h := V_mul_le a d j (b - j)
  rwa [show j + (b - j) = b by omega] at h

/-- `V(n,b) ≥ 1` on and below the diagonal. -/
theorem one_le_V {n b : ℕ} (h : b ≤ n) : 1 ≤ V n b := by
  have h1 := V_mul_le b (n - b) b 0
  rwa [V_self, V_zero, mul_one, Nat.add_zero, show b + (n - b) = n by omega] at h1

/-- `V(n,b) > 0` on and below the diagonal. -/
theorem V_pos {n b : ℕ} (h : b ≤ n) : 0 < V n b :=
  lt_of_lt_of_le zero_lt_one (one_le_V h)

/-! ## The upper cut -/

/-- A shifted sum of nonnegative terms is at most the full sum. -/
theorem sum_range_shift_le (g : ℕ → ℚ) (hg : ∀ j, 0 ≤ g j) (m K : ℕ) :
    ∑ j ∈ range K, g (m + j) ≤ ∑ j ∈ range (m + K), g j := by
  rw [sum_range_add]
  exact le_add_of_nonneg_left (sum_nonneg fun j _ => hg j)

/-- One term `x < a` of the upper cut step (first arrival in the left block), given the upper
cut for the row `a + d - 1 - x`. -/
theorem cut_upper_step_left (a d b x : ℕ)
    (ih : ∀ c, V (a + d - 1 - x) c ≤ ∑ j ∈ range (c + 1), V (a - 1 - x) j * V d (c - j)) :
    listMax ((List.range b).map fun m => V x m * V (a + d - 1 - x) (b - 1 - m)) ≤
      ∑ j ∈ range (b + 1), listMax ((List.range j).map fun m =>
        V x m * V (a - 1 - x) (j - 1 - m)) * V d (b - j) := by
  apply listMax_le (sum_nonneg fun j _ => mul_nonneg (listMax_nonneg _) (V_nonneg _ _))
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  rw [List.mem_range] at hm
  -- the term of the outer sum with index `j = m + 1 + k`
  let G : ℕ → ℚ := fun j => listMax ((List.range j).map fun m' =>
    V x m' * V (a - 1 - x) (j - 1 - m')) * V d (b - j)
  have hG : ∀ j, 0 ≤ G j := fun j => mul_nonneg (listMax_nonneg _) (V_nonneg _ _)
  calc V x m * V (a + d - 1 - x) (b - 1 - m)
      ≤ V x m * ∑ k ∈ range (b - 1 - m + 1), V (a - 1 - x) k * V d (b - 1 - m - k) :=
        mul_le_mul_of_nonneg_left (ih (b - 1 - m)) (V_nonneg _ _)
    _ = ∑ k ∈ range (b - 1 - m + 1), V x m * (V (a - 1 - x) k * V d (b - 1 - m - k)) := by
        rw [mul_sum]
    _ ≤ ∑ k ∈ range (b - 1 - m + 1), G (m + 1 + k) := by
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        have hmem : V x m * V (a - 1 - x) k ∈ (List.range (m + 1 + k)).map fun m' =>
            V x m' * V (a - 1 - x) (m + 1 + k - 1 - m') :=
          List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), by
            simp only [show m + 1 + k - 1 - m = k by omega]⟩
        rw [← mul_assoc, show b - 1 - m - k = b - (m + 1 + k) by omega]
        exact mul_le_mul_of_nonneg_right (le_listMax hmem) (V_nonneg _ _)
    _ ≤ ∑ j ∈ range (m + 1 + (b - 1 - m + 1)), G j := sum_range_shift_le G hG _ _
    _ = _ := by rw [show m + 1 + (b - 1 - m + 1) = b + 1 by omega]

/-- One term `x' < d` of the upper cut step (first arrival `a + x'` in the right block), given
the upper cut for the row `a + x'`. -/
theorem cut_upper_step_right (a d b x : ℕ)
    (ih : ∀ c, V (a + x) c ≤ ∑ j ∈ range (c + 1), V a j * V x (c - j)) :
    listMax ((List.range b).map fun m => V (a + x) m * V (a + d - 1 - (a + x)) (b - 1 - m)) ≤
      ∑ j ∈ range (b + 1), V a j * listMax ((List.range (b - j)).map fun m =>
        V x m * V (d - 1 - x) (b - j - 1 - m)) := by
  apply listMax_le (sum_nonneg fun j _ => mul_nonneg (V_nonneg _ _) (listMax_nonneg _))
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  rw [List.mem_range] at hm
  rw [show a + d - 1 - (a + x) = d - 1 - x by omega]
  calc V (a + x) m * V (d - 1 - x) (b - 1 - m)
      ≤ (∑ j ∈ range (m + 1), V a j * V x (m - j)) * V (d - 1 - x) (b - 1 - m) :=
        mul_le_mul_of_nonneg_right (ih m) (V_nonneg _ _)
    _ = ∑ j ∈ range (m + 1), V a j * (V x (m - j) * V (d - 1 - x) (b - 1 - m)) := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => mul_assoc _ _ _
    _ ≤ ∑ j ∈ range (m + 1), V a j * listMax ((List.range (b - j)).map fun m' =>
          V x m' * V (d - 1 - x) (b - j - 1 - m')) := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_range] at hj
        refine mul_le_mul_of_nonneg_left (le_listMax ?_) (V_nonneg _ _)
        exact List.mem_map.mpr ⟨m - j, List.mem_range.mpr (by omega), by
          simp only [show b - j - 1 - (m - j) = b - 1 - m by omega]⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        fun j _ _ => mul_nonneg (V_nonneg _ _) (listMax_nonneg _)

/-- The upper cut inequality for all rows `a + d = N`, by strong induction on `N`. -/
theorem cut_upper_aux (N : ℕ) : ∀ a d b : ℕ, a + d = N →
    V (a + d) b ≤ ∑ j ∈ range (b + 1), V a j * V d (b - j) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a d b hN
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [V_zero]
  · -- first arrival in the left block: `x < a`
    have h1 : ∑ x ∈ range a, listMax ((List.range b).map fun m =>
          V x m * V (a + d - 1 - x) (b - 1 - m)) ≤
        ∑ j ∈ range (b + 1), (j : ℚ) * V a j * V d (b - j) := by
      calc _ ≤ ∑ x ∈ range a, ∑ j ∈ range (b + 1), listMax ((List.range j).map fun m =>
              V x m * V (a - 1 - x) (j - 1 - m)) * V d (b - j) := by
            refine sum_le_sum fun x hx => ?_
            rw [mem_range] at hx
            refine cut_upper_step_left a d b x fun c => ?_
            have h := ih (a - 1 - x + d) (by omega) (a - 1 - x) d c rfl
            rwa [show a - 1 - x + d = a + d - 1 - x by omega] at h
        _ = ∑ j ∈ range (b + 1), ∑ x ∈ range a, listMax ((List.range j).map fun m =>
              V x m * V (a - 1 - x) (j - 1 - m)) * V d (b - j) := sum_comm
        _ = _ := by
            refine sum_congr rfl fun j _ => ?_
            rw [← sum_mul, ← V_rec a j]
    -- first arrival in the right block: `x = a + x'`, `x' < d`
    have h2 : ∑ x ∈ range d, listMax ((List.range b).map fun m =>
          V (a + x) m * V (a + d - 1 - (a + x)) (b - 1 - m)) ≤
        ∑ j ∈ range (b + 1), V a j * (((b - j : ℕ) : ℚ) * V d (b - j)) := by
      calc _ ≤ ∑ x ∈ range d, ∑ j ∈ range (b + 1),
              V a j * listMax ((List.range (b - j)).map
                fun m => V x m * V (d - 1 - x) (b - j - 1 - m)) := by
            refine sum_le_sum fun x hx => ?_
            rw [mem_range] at hx
            exact cut_upper_step_right a d b x fun c => ih (a + x) (by omega) a x c rfl
        _ = ∑ j ∈ range (b + 1), ∑ x ∈ range d, V a j * listMax ((List.range (b - j)).map
              fun m => V x m * V (d - 1 - x) (b - j - 1 - m)) := sum_comm
        _ = _ := by
            refine sum_congr rfl fun j _ => ?_
            rw [← mul_sum, ← V_rec d (b - j)]
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    refine le_of_mul_le_mul_left ?_ hb'
    rw [V_rec (a + d) b, sum_range_add, mul_sum]
    calc _ ≤ ∑ j ∈ range (b + 1), (j : ℚ) * V a j * V d (b - j) +
          ∑ j ∈ range (b + 1), V a j * (((b - j : ℕ) : ℚ) * V d (b - j)) := add_le_add h1 h2
      _ = _ := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [Nat.cast_sub (by omega : j ≤ b)]
        ring

/-- **Upper cut inequality** (research note §2): `V(a+d,b) ≤ Σ_j V(a,j) V(d,b−j)`. -/
theorem cut_upper (a d b : ℕ) :
    V (a + d) b ≤ ∑ j ∈ Finset.range (b + 1), V a j * V d (b - j) :=
  cut_upper_aux (a + d) a d b rfl

/-! ## `V ≤ C(n,b)` and `0 ≤ P ≤ 1` -/

/-- Pascal's inequality, the upper cut with `a = 1`:
`V(n+1,b+1) ≤ V(n,b) + V(n,b+1)`. -/
theorem V_succ_succ_le (n b : ℕ) : V (n + 1) (b + 1) ≤ V n b + V n (b + 1) := by
  have hs : ∑ j ∈ range (b + 1 + 1), V 1 j * V n (b + 1 - j) = V n b + V n (b + 1) := by
    have h0 : ∀ j ∈ range b, V 1 (j + 1 + 1) * V n (b + 1 - (j + 1 + 1)) = 0 :=
      fun j _ => by rw [V_eq_zero_of_lt (by omega : 1 < j + 1 + 1), zero_mul]
    rw [sum_range_succ', sum_range_succ', sum_eq_zero h0]
    simp [V_zero, V_self]
  have h := cut_upper 1 n (b + 1)
  rwa [Nat.add_comm 1 n, hs] at h

/-- `V(n,b) ≤ C(n,b)`. -/
theorem V_le_choose (n b : ℕ) : V n b ≤ (n.choose b : ℚ) := by
  induction n generalizing b with
  | zero =>
    rcases b with _ | b
    · simp [V_zero]
    · rw [V_eq_zero_of_lt (by omega)]
      exact Nat.cast_nonneg _
  | succ n ih =>
    rcases b with _ | b
    · simp [V_zero]
    · rw [Nat.choose_succ_succ', Nat.cast_add]
      exact (V_succ_succ_le n b).trans (add_le_add (ih b) (ih (b + 1)))

/-- `P(n,b) ≥ 0`. -/
theorem P_nonneg (n b : ℕ) : 0 ≤ P n b :=
  div_nonneg (V_nonneg n b) (Nat.cast_nonneg _)

/-- `P(n,b) > 0` on and below the diagonal. -/
theorem P_pos {n b : ℕ} (h : b ≤ n) : 0 < P n b :=
  div_pos (V_pos h) (Nat.cast_pos.mpr (Nat.choose_pos h))

/-- The value given by the recursion is at most `1`, as a probability must be. -/
theorem P_le_one (n b : ℕ) : P n b ≤ 1 :=
  div_le_one_of_le₀ (V_le_choose n b) (Nat.cast_nonneg _)

/-- With no boxes the game is always won: `P(n,0) = 1`. -/
theorem P_zero (n : ℕ) : P n 0 = 1 := by
  simp [P, V_zero]

/-- With as many boxes as values the game is always won: `P(n,n) = 1`. -/
theorem P_self (n : ℕ) : P n n = 1 := by
  simp [P, V_self]

/-! ## The row functions `M_n` and `Z_n` (research note §2) -/

/-- `M_n(u) = max_b V(n,b) u^b` (research note §2). -/
noncomputable def Mrow (n : ℕ) (u : ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun b => (V n b : ℝ) * u ^ b

/-- `Z_n(u) = Σ_b V(n,b) u^b` (research note §2). -/
noncomputable def Zrow (n : ℕ) (u : ℝ) : ℝ :=
  ∑ b ∈ Finset.range (n + 1), (V n b : ℝ) * u ^ b

/-- `M_n` is supermultiplicative. -/
theorem Mrow_mul_le (a d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Mrow a u * Mrow d u ≤ Mrow (a + d) u := by
  obtain ⟨i, hi, hMi⟩ := exists_mem_eq_sup' nonempty_range_add_one
    (fun b => (V a b : ℝ) * u ^ b)
  obtain ⟨j, hj, hMj⟩ := exists_mem_eq_sup' nonempty_range_add_one
    (fun b => (V d b : ℝ) * u ^ b)
  rw [mem_range] at hi hj
  unfold Mrow
  rw [hMi, hMj]
  have hV : (V a i : ℝ) * (V d j : ℝ) ≤ (V (a + d) (i + j) : ℝ) := by
    exact_mod_cast V_mul_le a d i j
  calc (V a i : ℝ) * u ^ i * ((V d j : ℝ) * u ^ j)
      = (V a i : ℝ) * (V d j : ℝ) * u ^ (i + j) := by rw [pow_add]; ring
    _ ≤ (V (a + d) (i + j) : ℝ) * u ^ (i + j) :=
      mul_le_mul_of_nonneg_right hV (pow_nonneg hu _)
    _ ≤ _ := le_sup' (fun b => (V (a + d) b : ℝ) * u ^ b) (mem_range.mpr (by omega))

/-- `Z_n` is the same sum over any longer range of exponents (the extra terms are `0`). -/
theorem Zrow_eq_sum (n M : ℕ) (h : n ≤ M) (u : ℝ) :
    Zrow n u = ∑ b ∈ range (M + 1), (V n b : ℝ) * u ^ b := by
  unfold Zrow
  refine sum_subset (range_subset_range.mpr (by omega)) fun b _ hb => ?_
  rw [mem_range, not_lt] at hb
  rw [V_eq_zero_of_lt (by omega), Rat.cast_zero, zero_mul]

/-- `Z_n` is submultiplicative. -/
theorem Zrow_le_mul (a d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Zrow (a + d) u ≤ Zrow a u * Zrow d u := by
  rw [Zrow_eq_sum a (a + d) (by omega), Zrow_eq_sum d (a + d) (by omega), sum_mul_sum]
  unfold Zrow
  calc ∑ b ∈ range (a + d + 1), (V (a + d) b : ℝ) * u ^ b
      ≤ ∑ b ∈ range (a + d + 1), ∑ j ∈ range (b + 1),
          (V a j : ℝ) * u ^ j * ((V d (b - j) : ℝ) * u ^ (b - j)) := by
        refine sum_le_sum fun b _ => ?_
        have hc : (V (a + d) b : ℝ) ≤
            ∑ j ∈ range (b + 1), (V a j : ℝ) * (V d (b - j) : ℝ) := by
          exact_mod_cast cut_upper a d b
        calc (V (a + d) b : ℝ) * u ^ b
            ≤ (∑ j ∈ range (b + 1), (V a j : ℝ) * (V d (b - j) : ℝ)) * u ^ b :=
              mul_le_mul_of_nonneg_right hc (pow_nonneg hu b)
          _ = _ := by
              rw [sum_mul]
              refine sum_congr rfl fun j hj => ?_
              rw [mem_range] at hj
              rw [show u ^ b = u ^ j * u ^ (b - j) by
                rw [← pow_add, show j + (b - j) = b by omega]]
              ring
    _ = ∑ j ∈ range (a + d + 1), ∑ k ∈ range (a + d + 1 - j),
          (V a j : ℝ) * u ^ j * ((V d k : ℝ) * u ^ k) :=
        sum_range_diag_flip _ fun j k => (V a j : ℝ) * u ^ j * ((V d k : ℝ) * u ^ k)
    _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        refine sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) ?_
        intro k _ _
        have ha : (0 : ℝ) ≤ V a j := by exact_mod_cast V_nonneg a j
        have hd : (0 : ℝ) ≤ V d k := by exact_mod_cast V_nonneg d k
        positivity

end PlaceIt
