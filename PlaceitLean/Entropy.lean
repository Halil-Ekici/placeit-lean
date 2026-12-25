import Mathlib

/-!
# PlaceIt: binomial coefficients and the binary entropy

For `k ≤ n` the quantity `C°(n, k) = n ^ n / (k ^ k · (n - k) ^ (n - k))` of the research note
(§10; `0 ^ 0 = 1`) is `exp (n · H (k / n))`, where `H = Real.binEntropy` is the binary entropy
with the natural logarithm (`exp_mul_binEntropy`). It is within a factor `n + 1` of the
binomial coefficient:

  `C(n, k) ≤ exp (n · H (k / n)) ≤ (n + 1) · C(n, k)`,

so `n · H (k / n) - log (n + 1) ≤ log C(n, k) ≤ n · H (k / n)`.

Proof: by the binomial theorem `n ^ n = (k + (n - k)) ^ n = ∑_{j ≤ n} T j` with
`T j = C(n, j) · k ^ j · (n - k) ^ (n - j)` (`binomTerm`). The term `j = k` is
`C(n, k) · k ^ k · (n - k) ^ (n - k)`, which gives the upper bound (`choose_mul_pow_le`). From
`C(n, j + 1) · (j + 1) = C(n, j) · (n - j)`,

  `T (j + 1) · ((j + 1) · (n - k)) = T j · ((n - j) · k)`   (`j < n`),

so `T` increases up to `j = k` and decreases after it. Hence `T k` is the largest of the
`n + 1` terms and `n ^ n ≤ (n + 1) · T k` (`pow_le_succ_mul_choose`). The statements about
`exp` and `log` follow by casting to `ℝ`.
-/

namespace PlaceIt

open Finset

/-! ## The terms of the binomial expansion of `(k + (n - k)) ^ n` -/

/-- The `j`-th term `C(n, j) · k ^ j · (n - k) ^ (n - j)` of the binomial expansion of
`(k + (n - k)) ^ n`. -/
def binomTerm (n k j : ℕ) : ℕ := n.choose j * k ^ j * (n - k) ^ (n - j)

/-- The binomial theorem for `n ^ n = (k + (n - k)) ^ n`. -/
theorem sum_binomTerm (n k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ range (n + 1), binomTerm n k j = n ^ n := by
  have h := add_pow k (n - k) n
  rw [Nat.add_sub_of_le hk] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  simp only [binomTerm, Nat.cast_id]
  ring

/-- Each term of the expansion is at most the sum `n ^ n`. -/
theorem binomTerm_le_pow {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) : binomTerm n k j ≤ n ^ n := by
  rw [← sum_binomTerm n k hk]
  exact single_le_sum (f := binomTerm n k) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_of_le hj))

/-- The ratio of two consecutive terms: `T (j + 1) · ((j + 1) · (n - k)) = T j · ((n - j) · k)`
for `j < n`. -/
theorem binomTerm_succ_mul (n k j : ℕ) (hj : j < n) :
    binomTerm n k (j + 1) * ((j + 1) * (n - k)) = binomTerm n k j * ((n - j) * k) := by
  have h1 := Nat.choose_succ_right_eq n j
  have h2 : n - j = n - (j + 1) + 1 := by omega
  simp only [binomTerm]
  rw [h2] at h1 ⊢
  generalize n - (j + 1) = m at h1 ⊢
  generalize n - k = r
  calc n.choose (j + 1) * k ^ (j + 1) * r ^ m * ((j + 1) * r)
      = (n.choose (j + 1) * (j + 1)) * (k ^ j * k * r ^ m * r) := by ring
    _ = (n.choose j * (m + 1)) * (k ^ j * k * r ^ m * r) := by rw [h1]
    _ = n.choose j * k ^ j * r ^ (m + 1) * ((m + 1) * k) := by ring

/-- The terms increase up to `j = k`. -/
theorem binomTerm_le_succ {n k j : ℕ} (hk : k ≤ n) (hj : j + 1 ≤ k) :
    binomTerm n k j ≤ binomTerm n k (j + 1) := by
  have h := binomTerm_succ_mul n k j (by omega)
  have hB : 0 < (n - j) * k := Nat.mul_pos (by omega) (by omega)
  have hAB : (j + 1) * (n - k) ≤ (n - j) * k :=
    calc (j + 1) * (n - k) ≤ k * (n - j) := Nat.mul_le_mul hj (by omega)
      _ = (n - j) * k := Nat.mul_comm _ _
  refine le_of_mul_le_mul_right ?_ hB
  calc binomTerm n k j * ((n - j) * k) = binomTerm n k (j + 1) * ((j + 1) * (n - k)) := h.symm
    _ ≤ binomTerm n k (j + 1) * ((n - j) * k) := Nat.mul_le_mul le_rfl hAB

/-- The terms decrease from `j = k` on. -/
theorem binomTerm_succ_le {n k j : ℕ} (hkj : k ≤ j) (hj : j < n) :
    binomTerm n k (j + 1) ≤ binomTerm n k j := by
  have h := binomTerm_succ_mul n k j hj
  have hA : 0 < (j + 1) * (n - k) := Nat.mul_pos (Nat.succ_pos j) (by omega)
  have hBA : (n - j) * k ≤ (j + 1) * (n - k) :=
    calc (n - j) * k ≤ (n - k) * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (j + 1) * (n - k) := Nat.mul_comm _ _
  refine le_of_mul_le_mul_right ?_ hA
  calc binomTerm n k (j + 1) * ((j + 1) * (n - k)) = binomTerm n k j * ((n - j) * k) := h
    _ ≤ binomTerm n k j * ((j + 1) * (n - k)) := Nat.mul_le_mul le_rfl hBA

/-- `T j ≤ T (j + d)` as long as `j + d ≤ k`. -/
theorem binomTerm_mono {n k j : ℕ} (hk : k ≤ n) (d : ℕ) (hd : j + d ≤ k) :
    binomTerm n k j ≤ binomTerm n k (j + d) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).trans (binomTerm_le_succ hk (by omega))

/-- `T (k + d) ≤ T k` as long as `k + d ≤ n`. -/
theorem binomTerm_anti {n k : ℕ} (d : ℕ) (hd : k + d ≤ n) :
    binomTerm n k (k + d) ≤ binomTerm n k k := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (binomTerm_succ_le (by omega) (by omega)).trans (ih (by omega))

/-- The term `j = k` is the largest. -/
theorem binomTerm_le_self {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) :
    binomTerm n k j ≤ binomTerm n k k := by
  rcases le_total j k with hjk | hkj
  · have h := binomTerm_mono (j := j) hk (k - j) (by omega)
    rwa [Nat.add_sub_of_le hjk] at h
  · have h := binomTerm_anti (n := n) (k := k) (j - k) (by omega)
    rwa [Nat.add_sub_of_le hkj] at h

/-! ## The two bounds in `ℕ` -/

/-- One term of the binomial expansion of `(k + (n-k))^n`. -/
theorem choose_mul_pow_le (n k : ℕ) (hk : k ≤ n) :
    n.choose k * k ^ k * (n - k) ^ (n - k) ≤ n ^ n :=
  binomTerm_le_pow hk hk

/-- The term `j = k` is the largest of the `n + 1` terms. -/
theorem pow_le_succ_mul_choose (n k : ℕ) (hk : k ≤ n) :
    n ^ n ≤ (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) := by
  rw [← sum_binomTerm n k hk]
  have h := sum_le_card_nsmul (range (n + 1)) (binomTerm n k) (binomTerm n k k)
    (fun j hj => binomTerm_le_self hk (by have := mem_range.1 hj; omega))
  rw [card_range, smul_eq_mul] at h
  exact h

/-! ## The binary entropy -/

/-- `n · H(k/n) = n log n - k log k - (n - k) log (n - k)` for `0 < k < n`. -/
theorem mul_binEntropy_eq {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (n : ℝ) * Real.binEntropy (k / n) =
      n * Real.log n - k * Real.log k - ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hk0.trans hkn
  have hn' : (n : ℝ) ≠ 0 := hn.ne'
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn.le
  have hm : (0 : ℝ) < (n : ℝ) - k := by
    rw [← hcast]
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have h1 : (1 : ℝ) - k / n = ((n : ℝ) - k) / n := by field_simp
  rw [hcast, Real.binEntropy, h1, Real.log_inv, Real.log_inv, Real.log_div hk'.ne' hn',
    Real.log_div hm.ne' hn']
  field_simp
  ring

/-- `k ^ k · (n - k) ^ (n - k) > 0` (with `0 ^ 0 = 1`). -/
theorem weight_pos (n k : ℕ) : (0 : ℝ) < (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) := by
  have h : ∀ a : ℕ, (0 : ℝ) < (a : ℝ) ^ a := fun a => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact pow_pos (by exact_mod_cast ha) a
  exact mul_pos (h k) (h (n - k))

/-- `exp(n·H(k/n)) · k^k (n-k)^(n-k) = n^n`. -/
theorem exp_mul_binEntropy (n k : ℕ) (hk : k ≤ n) :
    Real.exp (n * Real.binEntropy (k / n)) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))
      = (n : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  rcases hk.lt_or_eq with hkn | hkn
  · have hn : (0 : ℝ) < n := by exact_mod_cast hk0.trans hkn
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hm : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
    have hA : (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) =
        Real.exp (k * Real.log k + ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ)) := by
      rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos hk' k),
        Real.exp_log (pow_pos hm _)]
    have hsum : (n : ℝ) * Real.log n - k * Real.log k
          - ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ)
          + (k * Real.log k + ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ))
        = Real.log ((n : ℝ) ^ n) := by
      rw [Real.log_pow]
      ring
    rw [hA, ← Real.exp_add, mul_binEntropy_eq hk0 hkn, hsum, Real.exp_log (pow_pos hn n)]
  · subst hkn
    simp [hk0.ne']

/-! ## The bounds with the binary entropy -/

/-- `C(n, k) ≤ exp (n · H (k / n))`. -/
theorem choose_le_exp_binEntropy (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp (n * Real.binEntropy (k / n)) := by
  refine le_of_mul_le_mul_right ?_ (weight_pos n k)
  rw [exp_mul_binEntropy n k hk, ← mul_assoc]
  exact_mod_cast choose_mul_pow_le n k hk

/-- `exp (n · H (k / n)) ≤ (n + 1) · C(n, k)`. -/
theorem exp_binEntropy_le_choose (n k : ℕ) (hk : k ≤ n) :
    Real.exp (n * Real.binEntropy (k / n)) ≤ (n + 1) * n.choose k := by
  have h : (n : ℝ) ^ n ≤
      ((n : ℝ) + 1) * ((n.choose k : ℝ) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
    rw [← mul_assoc (n.choose k : ℝ)]
    exact_mod_cast pow_le_succ_mul_choose n k hk
  refine le_of_mul_le_mul_right ?_ (weight_pos n k)
  calc Real.exp (n * Real.binEntropy (k / n)) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))
      = (n : ℝ) ^ n := exp_mul_binEntropy n k hk
    _ ≤ ((n : ℝ) + 1) * ((n.choose k : ℝ) * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := h
    _ = ((n : ℝ) + 1) * n.choose k * ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by ring

/-- `log C(n, k) ≤ n · H (k / n)`. -/
theorem log_choose_le (n k : ℕ) (hk : k ≤ n) :
    Real.log (n.choose k) ≤ n * Real.binEntropy (k / n) := by
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  exact (Real.log_le_iff_le_exp hC).2 (choose_le_exp_binEntropy n k hk)

/-- `n · H (k / n) - log (n + 1) ≤ log C(n, k)`. -/
theorem le_log_choose (n k : ℕ) (hk : k ≤ n) :
    n * Real.binEntropy (k / n) - Real.log (n + 1) ≤ Real.log (n.choose k) := by
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h : (n : ℝ) * Real.binEntropy (k / n) ≤ Real.log ((n + 1) * n.choose k) :=
    (Real.le_log_iff_exp_le (mul_pos hn hC)).2 (exp_binEntropy_le_choose n k hk)
  rw [Real.log_mul hn.ne' hC.ne'] at h
  linarith

end PlaceIt
