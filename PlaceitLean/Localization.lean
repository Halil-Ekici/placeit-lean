import PlaceitLean.Progress
import PlaceitLean.Inequalities
import PlaceitLean.Entropy

/-!
# PlaceIt: localization of the hardest box ratio

For a shape limit `g` (`ShapeLimit g`) that is continuous on `[0,1]` this file proves
`Localization g`: the minimizers of `F = g - H` on `[0,1]` form a nonempty set `M`, and every
choice of hardest box counts `B*(A)` has `infDist (B*(A) / A) M → 0`.

Proof (research note §2 item 4):

* `(1/n) log P(n,k) = logV n (k/n) - (1/n) log C(n,k)` (`log_P_div`), and
  `n H(k/n) - log (n+1) ≤ log C(n,k) ≤ n H(k/n)` (`PlaceitLean.Entropy`). With the uniform
  convergence of `logV n` to `g` this gives `(1/n) log P(n,k) → F(k/n)` uniformly in `k ≤ n`
  (`logP_sub_F_tendsto`).
* `F` is continuous on the compact set `[0,1]`, so `M` is nonempty (`minimizers_nonempty`).
* For a minimizer `x` and `k_A = max 1 ⌊A x⌋₊`, the hardest `B = B*(A)` has
  `P(A,B) ≤ P(A,k_A)`, so `F(B/A) ≤ F(k_A/A) + o(1) → F(x)`; and `F(x) ≤ F(B/A)`. Hence
  `F(B*(A)/A) → min F` (`F_hardest_tendsto`).
* On the compact set `K = {y ∈ [0,1] | ε ≤ infDist y M}` the minimum of `F` is larger than
  `min F`, so eventually `B*(A)/A ∉ K` (`localization_of_continuousOn`).

The continuity of `g` is a hypothesis here.
-/

namespace PlaceIt

open Filter Topology Set

/-! ## Helpers -/

/-- `k / n ∈ [0,1]` for `k ≤ n`. -/
theorem loc_div_mem_Icc {n k : ℕ} (hk : k ≤ n) : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)⟩

/-- `F g` is continuous on `[0,1]` if `g` is. -/
theorem loc_continuousOn_F {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ContinuousOn (F g) (Icc (0 : ℝ) 1) :=
  hc.sub Real.binEntropy_continuous.continuousOn

/-- What `B ∈ hardest A` says. -/
theorem loc_hardest_spec {A B : ℕ} (h : B ∈ hardest A) :
    1 ≤ B ∧ B ≤ A ∧ ∀ k, 1 ≤ k → k ≤ A → P A B ≤ P A k := by
  obtain ⟨hB, hmin⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hB
  exact ⟨h1, h2, fun k hk1 hk2 => hmin k (Finset.mem_Icc.2 ⟨hk1, hk2⟩)⟩

/-- `log (n + 1) / n → 0`. -/
theorem loc_tendsto_log_succ_div :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr fun n => ?_
  simp only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right]

/-! ## `(1/n) log P(n,k)` and `F` -/

/-- `(1/n) log P(n,k)` in terms of `logV` and the binomial coefficient. -/
theorem log_P_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Real.log ((P n k : ℚ) : ℝ) / n
      = logV n ((k : ℝ) / n) - Real.log (n.choose k) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hfl : ⌊(n : ℝ) * ((k : ℝ) / n)⌋₊ = k := by
    rw [mul_div_cancel₀ _ hn0, Nat.floor_natCast]
  have hV : (0 : ℝ) < ((V n k : ℚ) : ℝ) := by exact_mod_cast V_pos hk
  have hC : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hP : ((P n k : ℚ) : ℝ) = ((V n k : ℚ) : ℝ) / (n.choose k : ℝ) := by
    simp only [P, Rat.cast_div, Rat.cast_natCast]
  rw [logV, hfl, hP, Real.log_div hV.ne' hC.ne', sub_div]

/-- Research note §2 item 4, first part: `(1/n) log P(n,k) → F(k/n)` uniformly in `k`. -/
theorem logP_sub_F_tendsto {g : ℝ → ℝ} (hg : ShapeLimit g) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n →
      |Real.log ((P n k : ℚ) : ℝ) / n - F g ((k : ℝ) / n)| < ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hU := Metric.tendstoUniformlyOn_iff.1 hg (ε / 2) hε2
  have hL := loc_tendsto_log_succ_div.eventually_lt_const hε2
  filter_upwards [hU, hL, eventually_ge_atTop 1] with n hUn hLn hn k hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hUn _ (loc_div_mem_Icc hk)
  rw [Real.dist_eq, abs_lt] at h1
  have hc1 : Real.log (n.choose k) / n ≤ Real.binEntropy (k / n) := by
    rw [div_le_iff₀ hnpos]
    linarith [log_choose_le n k hk]
  have hc2 : Real.binEntropy (k / n) ≤ Real.log (n.choose k) / n + Real.log (n + 1) / n := by
    rw [← add_div, le_div_iff₀ hnpos]
    linarith [le_log_choose n k hk]
  rw [log_P_div hn hk, F, abs_lt]
  constructor <;> linarith [h1.1, h1.2]

/-! ## Minimizers and the hardest ratios -/

/-- The set of minimizers is nonempty. -/
theorem minimizers_nonempty {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (Minimizers g).Nonempty := by
  obtain ⟨x, hx, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) (loc_continuousOn_F hc)
  exact ⟨x, hx, isMinOn_iff.1 hmin⟩

/-- `k_A = max 1 ⌊A x⌋₊` satisfies `1 ≤ k_A ≤ A` for `x ∈ [0,1]`, `A ≥ 1`. -/
theorem loc_approx_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {A : ℕ} (hA : 1 ≤ A) :
    1 ≤ max 1 ⌊(A : ℝ) * x⌋₊ ∧ max 1 ⌊(A : ℝ) * x⌋₊ ≤ A :=
  ⟨le_max_left _ _, max_le hA (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg A) hx.2))⟩

/-- `k_A / A → x`. -/
theorem loc_approx_tendsto {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun A : ℕ => ((max 1 ⌊(A : ℝ) * x⌋₊ : ℕ) : ℝ) / A) atTop (𝓝 x) := by
  have h0 : Tendsto (fun A : ℕ => 1 / (A : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun A : ℕ => x - 1 / (A : ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub h0
  have hhi : Tendsto (fun A : ℕ => x + 1 / (A : ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with A hA
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have h1 := Nat.lt_floor_add_one ((A : ℝ) * x)
    have h2 : (⌊(A : ℝ) * x⌋₊ : ℝ) ≤ ((max 1 ⌊(A : ℝ) * x⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    rw [le_div_iff₀ hA', sub_mul, one_div_mul_cancel hA'.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with A hA
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have hAx : 0 ≤ (A : ℝ) * x := mul_nonneg hA'.le hx.1
    have h1 := Nat.floor_le hAx
    have h2 : ((max 1 ⌊(A : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ (A : ℝ) * x + 1 := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith)
    rw [div_le_iff₀ hA', add_mul, one_div_mul_cancel hA'.ne']
    linarith

/-- `F (k_A / A) → F x`, by continuity of `F` on `[0,1]`. -/
theorem loc_F_approx_tendsto {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0 : ℝ) 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun A : ℕ => F g (((max 1 ⌊(A : ℝ) * x⌋₊ : ℕ) : ℝ) / A)) atTop (𝓝 (F g x)) := by
  have hmem : ∀ᶠ A : ℕ in atTop,
      ((max 1 ⌊(A : ℝ) * x⌋₊ : ℕ) : ℝ) / A ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with A hA
    exact loc_div_mem_Icc (loc_approx_mem hx hA).2
  exact ((loc_continuousOn_F hc) x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨loc_approx_tendsto hx, hmem⟩)

/-- `log P(A,B)/A ≤ log P(A,k)/A` when `P(A,B) ≤ P(A,k)` and `B ≤ A`. -/
theorem loc_log_P_div_le {A B k : ℕ} (hB : B ≤ A) (h : P A B ≤ P A k) :
    Real.log ((P A B : ℚ) : ℝ) / A ≤ Real.log ((P A k : ℚ) : ℝ) / A := by
  have hPB : (0 : ℝ) < ((P A B : ℚ) : ℝ) := by exact_mod_cast P_pos hB
  have hle : ((P A B : ℚ) : ℝ) ≤ ((P A k : ℚ) : ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right (Real.log_le_log hPB hle) (Nat.cast_nonneg A)

/-- The value of `F` at the hardest ratios tends to the minimum of `F`. -/
theorem F_hardest_tendsto {g : ℝ → ℝ} (hg : ShapeLimit g)
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Minimizers g)
    (Bs : ℕ → ℕ) (hBs : ∀ A, 1 ≤ A → Bs A ∈ hardest A) :
    Tendsto (fun A => F g ((Bs A : ℝ) / A)) atTop (𝓝 (F g x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with A hA
    exact ha.trans_le (hx.2 _ (loc_div_mem_Icc (loc_hardest_spec (hBs A hA)).2.1))
  · obtain ⟨δ, hδ, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ 3 * δ = a - F g x :=
      ⟨(a - F g x) / 3, by linarith, by ring⟩
    have hk := (loc_F_approx_tendsto hc hx.1).eventually_lt_const
      (show F g x < F g x + δ by linarith)
    filter_upwards [logP_sub_F_tendsto hg δ hδ, hk, eventually_ge_atTop 1] with A hP hkA hA
    obtain ⟨-, h2, hmin⟩ := loc_hardest_spec (hBs A hA)
    obtain ⟨hk1, hk2⟩ := loc_approx_mem hx.1 hA
    have hlog := loc_log_P_div_le h2 (hmin _ hk1 hk2)
    have e1 := abs_lt.1 (hP _ h2)
    have e2 := abs_lt.1 (hP _ hk2)
    linarith [e1.1, e1.2, e2.1, e2.2]

/-- For `ε > 0`, eventually the hardest ratio is within `ε` of the minimizers. -/
theorem loc_eventually_infDist_lt {g : ℝ → ℝ} (hg : ShapeLimit g)
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Minimizers g)
    (Bs : ℕ → ℕ) (hBs : ∀ A, 1 ≤ A → Bs A ∈ hardest A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, Metric.infDist ((Bs A : ℝ) / A) (Minimizers g) < ε := by
  set K := Icc (0 : ℝ) 1 ∩ {y | ε ≤ Metric.infDist y (Minimizers g)}
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  have hmemIcc : ∀ᶠ A : ℕ in atTop, ((Bs A : ℝ) / A) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with A hA
    exact loc_div_mem_Icc (loc_hardest_spec (hBs A hA)).2.1
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · filter_upwards [hmemIcc] with A hA
    by_contra hcon
    have hmemK : ((Bs A : ℝ) / A) ∈ K := Set.mem_inter hA (not_lt.1 hcon)
    simp [hKe] at hmemK
  · obtain ⟨y₀, hy₀K, hy₀min⟩ :=
      hK.exists_isMinOn hKne ((loc_continuousOn_F hc).mono inter_subset_left)
    have hy₀ε : ε ≤ Metric.infDist y₀ (Minimizers g) := hy₀K.2
    have hy₀M : y₀ ∉ Minimizers g := by
      intro hy
      have h0 := Metric.infDist_zero_of_mem hy
      linarith
    have hlt : F g x < F g y₀ := by
      have hnot : ¬ ∀ s ∈ Icc (0 : ℝ) 1, F g y₀ ≤ F g s := fun h => hy₀M ⟨hy₀K.1, h⟩
      push Not at hnot
      obtain ⟨s, hs, hlt⟩ := hnot
      exact (hx.2 s hs).trans_lt hlt
    filter_upwards [hmemIcc, (F_hardest_tendsto hg hc hx Bs hBs).eventually_lt_const hlt]
      with A hA hFA
    by_contra hcon
    have hmemK : ((Bs A : ℝ) / A) ∈ K := Set.mem_inter hA (not_lt.1 hcon)
    have := isMinOn_iff.1 hy₀min _ hmemK
    linarith

/-- **Localization** (research note §2 item 4), for a shape limit that is continuous on
`[0,1]`. -/
theorem localization_of_continuousOn {g : ℝ → ℝ} (hg : ShapeLimit g)
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) : Localization g := by
  obtain ⟨x, hx⟩ := minimizers_nonempty hc
  refine ⟨⟨x, hx⟩, fun Bs hBs => tendsto_order.2 ⟨fun a ha => ?_, fun ε hε => ?_⟩⟩
  · exact Eventually.of_forall fun A => ha.trans_le Metric.infDist_nonneg
  · exact loc_eventually_infDist_lt hg hc hx Bs hBs hε

end PlaceIt
