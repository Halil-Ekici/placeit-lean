import PlaceitLean.Progress
import PlaceitLean.Inequalities
import PlaceitLean.Entropy

/-!
# PlaceIt: bounds on `logV` and the two-point comparison

`logV n t = (1/n) · log V(n, ⌊n t⌋)` (`PlaceitLean.Progress`). This file proves the facts on
`logV` from which the shape limit of the research note (§2 item 1) follows.

* **Copies of a game.** If `k·c ≤ b` and `k·(m−c) ≤ n−b` then `V(m,c)^k ≤ V(n,b)`
  (`V_pow_le`). By the lower cut inequality `V_mul_le`, `k` copies of the game `(m,c)` give
  `V(m,c)^k ≤ V(k m, k c)`; the rest `(n − k m, b − k c)` is a game with `V ≥ 1` (`one_le_V`),
  and one more application of `V_mul_le` puts the two together.
* **Bounds.** `logV n (k/n) = (1/n) log V(n,k)` (`logV_natCast_div`), and on `[0,1]`
  `0 ≤ logV n t ≤ H(⌊n t⌋/n)` (`logV_nonneg`, `logV_le_binEntropy`), from
  `1 ≤ V(n,b) ≤ C(n,b)` (`one_le_V`, `V_le_choose`) and `log C(n,b) ≤ n H(b/n)`
  (`log_choose_le`).
* **Comparison.** For `s ∈ [η, 1−η]` and `t ∈ [0,1]`,
  `logV m s − ((|t−s| + 1/m)/η + m/n) ≤ logV n t` (`logV_compare`). Put `c = ⌊m s⌋`,
  `b = ⌊n t⌋`, `θ = 1 − (|t−s| + 1/m)/η` and `k = ⌊n θ / m⌋`. Because `s/η ≥ 1` and
  `(1 − s + 1/m)/η ≥ 1`, the `k` copies of `(m,c)` fit into `(n,b)`: `k c ≤ b` and
  `k (m − c) ≤ n − b`. So `k · log V(m,c) ≤ log V(n,b)` by `V_pow_le`. Finally `k m ≥ n θ − m`
  and `0 ≤ logV m s ≤ log 2 ≤ 1` give the bound.
-/

namespace PlaceIt
open Filter Topology Set

/-! ## Copies of a game -/

/-- `k` copies of the game `(m,c)` side by side: `V(m,c)^k ≤ V(k m, k c)`. -/
theorem shape_V_pow_le_mul (m c k : ℕ) : V m c ^ k ≤ V (k * m) (k * c) := by
  induction k with
  | zero => simp [V_zero]
  | succ k ih =>
    rw [pow_succ, show (k + 1) * m = k * m + m by ring, show (k + 1) * c = k * c + c by ring]
    exact (mul_le_mul_of_nonneg_right ih (V_nonneg m c)).trans (V_mul_le _ _ _ _)

/-- `k` copies of the game `(m,c)` fit into the game `(n,b)`:
if `k·c ≤ b` and `k·(m−c) ≤ n−b` then `V(m,c)^k ≤ V(n,b)`. -/
theorem V_pow_le {m c n b k : ℕ} (hc : c ≤ m) (hb : b ≤ n) (h1 : k * c ≤ b)
    (h2 : k * (m - c) ≤ n - b) : V m c ^ k ≤ V n b := by
  have hsplit : k * m = k * c + k * (m - c) := by
    rw [← mul_add, Nat.add_sub_of_le hc]
  have hq : b - k * c ≤ n - k * m := by omega
  have h3 := V_mul_le (k * m) (n - k * m) (k * c) (b - k * c)
  rw [show k * m + (n - k * m) = n by omega, show k * c + (b - k * c) = b by omega] at h3
  calc V m c ^ k ≤ V (k * m) (k * c) := shape_V_pow_le_mul m c k
    _ ≤ V (k * m) (k * c) * V (n - k * m) (b - k * c) :=
      le_mul_of_one_le_right (V_nonneg _ _) (one_le_V hq)
    _ ≤ V n b := h3

/-! ## Bounds on `logV` -/

/-- `⌊n t⌋ ≤ n` for `t ≤ 1`. -/
theorem shape_floor_mul_le (n : ℕ) {t : ℝ} (ht : t ≤ 1) : ⌊(n : ℝ) * t⌋₊ ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) ht)

/-- `logV` at the grid point `k/n`. -/
theorem logV_natCast_div {n k : ℕ} (hn : 1 ≤ n) :
    logV n ((k : ℝ) / n) = Real.log ((V n k : ℚ) : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold logV
  rw [mul_div_cancel₀ (k : ℝ) hn', Nat.floor_natCast]

/-- `logV` is nonnegative on `[0,1]`, because `V(n,b) ≥ 1` for `b ≤ n`. -/
theorem logV_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ logV n t := by
  unfold logV
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg n)
  exact_mod_cast one_le_V (shape_floor_mul_le n ht.2)

/-- `log V(n,b) ≤ n · H(b/n)` for `b ≤ n`, from `V(n,b) ≤ C(n,b)`. -/
theorem shape_log_V_le {n b : ℕ} (hb : b ≤ n) :
    Real.log ((V n b : ℚ) : ℝ) ≤ n * Real.binEntropy ((b : ℝ) / n) := by
  have hV : (0 : ℝ) < ((V n b : ℚ) : ℝ) := by exact_mod_cast V_pos hb
  have h1 : Real.log ((V n b : ℚ) : ℝ) ≤ Real.log (n.choose b) :=
    Real.log_le_log hV (by exact_mod_cast V_le_choose n b)
  exact h1.trans (log_choose_le n b hb)

/-- `logV n t ≤ H(⌊n t⌋/n)` on `[0,1]`. -/
theorem logV_le_binEntropy {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    logV n t ≤ Real.binEntropy ((⌊(n : ℝ) * t⌋₊ : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold logV
  rw [div_le_iff₀ hn']
  exact (shape_log_V_le (shape_floor_mul_le n ht.2)).trans_eq (mul_comm _ _)

/-! ## The two-point comparison -/

/-- `log 2 ≤ 1`. -/
theorem shape_log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- The two-point comparison behind the shape limit. -/
theorem logV_compare {η s t : ℝ} {m n : ℕ} (hη : 0 < η) (hs : s ∈ Icc η (1 - η))
    (ht : t ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    logV m s - ((|t - s| + 1 / m) / η + m / n) ≤ logV n t := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ 1 / m := one_div_nonneg.mpr hM.le
  have hs0 : 0 ≤ s := hη.le.trans hs1
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
  -- `0 ≤ logV m s ≤ 1`
  have hL0 : 0 ≤ logV m s := logV_nonneg m hsI
  have hL1 : logV m s ≤ 1 :=
    (logV_le_binEntropy hm hsI).trans (Real.binEntropy_le_log_two.trans shape_log_two_le_one)
  -- the error `X`, the fraction `θ`, the grid points `c`, `b`, and the number `k` of copies
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |t - s| + 1 / m := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 - X / η := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌊(m : ℝ) * s⌋₊ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌊(n : ℝ) * t⌋₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(n : ℝ) * θ / m⌋₊ := ⟨_, rfl⟩
  have hcm : c ≤ m := by rw [hc]; exact shape_floor_mul_le m hsI.2
  have hbn : b ≤ n := by rw [hb]; exact shape_floor_mul_le n ht1
  have hcs : (c : ℝ) ≤ m * s := by rw [hc]; exact Nat.floor_le (mul_nonneg hM.le hs0)
  have hcs' : (m : ℝ) * s < c + 1 := by rw [hc]; exact Nat.lt_floor_add_one _
  have hbt : (b : ℝ) ≤ n * t := by rw [hb]; exact Nat.floor_le (mul_nonneg hN.le ht0)
  have hk1 : (n : ℝ) * θ / m < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  -- the `k` copies of `(m,c)` fit into `(n,b)`
  have hcount : k * c ≤ b ∧ k * (m - c) ≤ n - b := by
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · have hk0 : k = 0 := by
        rw [hk]
        refine Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hM.le)
        exact mul_nonpos_of_nonneg_of_nonpos hN.le hθ0
      simp [hk0]
    · have hkθ : (k : ℝ) * m ≤ n * θ := by
        have h := Nat.floor_le (div_nonneg (mul_nonneg hN.le hθ0.le) hM.le)
        rw [← hk, le_div_iff₀ hM] at h
        exact h
      constructor
      · -- `θ s ≤ t`, because `s / η ≥ 1`
        have hXs : X ≤ s * X / η := by
          rw [le_div_iff₀ hη]
          have h := mul_le_mul_of_nonneg_left hs1 hX0
          linarith
        have hθs : θ * s ≤ t := by
          have h1 : θ * s = s - s * X / η := by rw [hθ]; ring
          have h2 : s - t ≤ |t - s| := by rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have hreal : ((k * c : ℕ) : ℝ) ≤ n * t := by
          push_cast
          calc (k : ℝ) * c ≤ k * (m * s) := mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg k)
            _ = (k * m) * s := by ring
            _ ≤ (n * θ) * s := mul_le_mul_of_nonneg_right hkθ hs0
            _ = n * (θ * s) := by ring
            _ ≤ n * t := mul_le_mul_of_nonneg_left hθs hN.le
        rw [hb]
        exact Nat.le_floor hreal
      · -- `θ Y ≤ 1 - t` for `Y = 1 - s + 1/m`, because `Y / η ≥ 1`
        obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 1 - s + 1 / m := ⟨_, rfl⟩
        have hηY : η ≤ Y := by rw [hY]; linarith
        have hmY : (m : ℝ) * Y = m - m * s + 1 := by
          rw [hY, mul_add, mul_one_div_cancel hM.ne']
          ring
        have hXY : X ≤ Y * X / η := by
          rw [le_div_iff₀ hη]
          have h := mul_le_mul_of_nonneg_left hηY hX0
          linarith
        have hθY : θ * Y ≤ 1 - t := by
          have h1 : θ * Y = Y - Y * X / η := by rw [hθ]; ring
          have h2 : t - s ≤ |t - s| := le_abs_self _
          linarith
        have hreal : (k : ℝ) * ((m : ℝ) - c) ≤ (n : ℝ) - b := by
          calc (k : ℝ) * ((m : ℝ) - c) ≤ k * (m * Y) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
                linarith
            _ = (k * m) * Y := by ring
            _ ≤ (n * θ) * Y := mul_le_mul_of_nonneg_right hkθ (hη.le.trans hηY)
            _ = n * (θ * Y) := by ring
            _ ≤ n * (1 - t) := mul_le_mul_of_nonneg_left hθY hN.le
            _ ≤ (n : ℝ) - b := by linarith
        have h' : ((k * (m - c) : ℕ) : ℝ) ≤ ((n - b : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hcm, Nat.cast_sub hbn]
          exact hreal
        exact Nat.cast_le.mp h'
  -- `k · log V(m,c) ≤ log V(n,b)` by `V_pow_le`
  have hVc : (0 : ℝ) < ((V m c : ℚ) : ℝ) := by exact_mod_cast V_pos hcm
  have hlog : (k : ℝ) * Real.log ((V m c : ℚ) : ℝ) ≤ Real.log ((V n b : ℚ) : ℝ) := by
    rw [← Real.log_pow]
    refine Real.log_le_log (pow_pos hVc k) ?_
    exact_mod_cast V_pow_le hcm hbn hcount.1 hcount.2
  have hLm : Real.log ((V m c : ℚ) : ℝ) = m * logV m s := by
    rw [hc]
    unfold logV
    rw [mul_div_cancel₀ _ hM.ne']
  have hLn : Real.log ((V n b : ℚ) : ℝ) = n * logV n t := by
    rw [hb]
    unfold logV
    rw [mul_div_cancel₀ _ hN.ne']
  -- `k m ≥ n θ − m`, and the final estimate
  have hkm : (n : ℝ) * θ - m ≤ k * m := by
    rw [div_lt_iff₀ hM] at hk1
    linarith
  have hQ : 0 ≤ (n : ℝ) * (X / η) + m :=
    add_nonneg (mul_nonneg hN.le (div_nonneg hX0 hη.le)) hM.le
  have h5 : ((n : ℝ) * θ - m) * logV m s ≤ (k * m) * logV m s :=
    mul_le_mul_of_nonneg_right hkm hL0
  have h6 : ((n : ℝ) * (X / η) + m) * logV m s ≤ ((n : ℝ) * (X / η) + m) * 1 :=
    mul_le_mul_of_nonneg_left hL1 hQ
  have h7 : (n : ℝ) * θ * logV m s = n * logV m s - n * (X / η) * logV m s := by
    rw [hθ]; ring
  have h8 : (n : ℝ) * ((m : ℝ) / n) = m := mul_div_cancel₀ _ hN.ne'
  have h9 : (k : ℝ) * (m * logV m s) ≤ n * logV n t := by
    rw [← hLm, ← hLn]
    exact hlog
  refine le_of_mul_le_mul_left ?_ hN
  linarith

end PlaceIt
