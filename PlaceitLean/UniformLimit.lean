import Mathlib

/-!
# PlaceIt: the analysis behind the shape limit

This file proves the real-analysis core of the **shape limit**, the uniform convergence of
`(1/n) · log V(n, ⌊n t⌋)` on `[0,1]`, for an abstract family of functions. It needs only
Mathlib; another file applies it to `φ n t = logV n t`.

* `IsShapeFamily φ` collects the three properties that are used: `φ n` is nonnegative on
  `[0,1]`, bounded by the binary entropy `H` (`Real.binEntropy`) of the rounded point
  `⌊n t⌋₊ / n`, and almost superadditive in `n` with a Lipschitz-type control in `t`
  (`IsShapeFamily.compare`).
* Pointwise limits exist (`IsShapeFamily.exists_tendsto`). In the interior this is an abstract
  lemma on almost monotone sequences (`tendsto_of_almost_mono`): the limit of `x n` is the
  supremum of `x m - a m`. At `t = 0` and `t = 1` the functions vanish.
* Every pointwise limit `g` satisfies `0 ≤ g ≤ H` on `[0,1]`, the one-sided Lipschitz bound
  `g s - |t - s| / η ≤ g t` for `s ∈ [η, 1-η]` (`IsShapeFamily.limit_sub_le`, obtained by letting
  first `n` and then `m` tend to infinity in `compare`), and is continuous on `[0,1]`
  (`IsShapeFamily.limit_continuousOn`).
* The convergence is uniform on `[0,1]` (`IsShapeFamily.tendstoUniformlyOn`). On `[η, 1-η]` the
  upper bound is uniform at once and the lower bound follows from `compare` and a finite cover
  of the compact interval (`IsShapeFamily.eventually_abs_sub_le_of_mem_Icc`). Near `0` and `1`
  both `φ n` and `g` lie between `0` and `H (2η)`, which is small
  (`IsShapeFamily.abs_sub_le_of_near_boundary`).
-/

namespace PlaceIt

open Filter Topology Set

/-- A sequence of functions on `[0,1]` that behaves like `(1/n) log V(n, ⌊n t⌋)`:
nonnegative, bounded by the entropy of the rounded point, and almost superadditive in `n`
with a Lipschitz-type control in `t`. -/
structure IsShapeFamily (φ : ℕ → ℝ → ℝ) : Prop where
  nonneg : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ n t
  le_entropy : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc (0 : ℝ) 1,
    φ n t ≤ Real.binEntropy ((⌊(n : ℝ) * t⌋₊ : ℝ) / n)
  compare : ∀ (η s t : ℝ) (m n : ℕ), 0 < η → s ∈ Icc η (1 - η) → t ∈ Icc (0 : ℝ) 1 →
    1 ≤ m → 1 ≤ n → φ m s - ((|t - s| + 1 / m) / η + m / n) ≤ φ n t

/-! ### Elementary facts -/

/-- A point of `[η, 1-η]` with `0 < η` lies in `[0,1]`. -/
theorem mem_Icc_zero_one_of_mem_Icc {η s : ℝ} (hη : 0 < η) (hs : s ∈ Icc η (1 - η)) :
    s ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- `c / n` is eventually at most `δ`, for every `δ > 0`. -/
theorem eventually_div_natCast_le (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ≤ δ :=
  (tendsto_const_div_atTop_nhds_zero_nat c).eventually (eventually_le_nhds hδ)

/-- The rounded point: `t - 1/n ≤ ⌊n t⌋₊ / n ≤ t` for `t ≥ 0` and `n ≥ 1`. -/
theorem floor_mul_div_bounds {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    t - 1 / n ≤ (⌊(n : ℝ) * t⌋₊ : ℝ) / n ∧ (⌊(n : ℝ) * t⌋₊ : ℝ) / n ≤ t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  constructor
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
    have := Nat.lt_floor_add_one ((n : ℝ) * t)
    linarith
  · rw [div_le_iff₀ hn']
    have := Nat.floor_le (mul_nonneg hn'.le ht)
    linarith

/-- The rounded point `⌊n t⌋₊ / n` tends to `t`. -/
theorem tendsto_floor_mul_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * t⌋₊ : ℝ) / n) atTop (𝓝 t) := by
  have hlow : Tendsto (fun n : ℕ => t - 1 / (n : ℝ)) atTop (𝓝 (t - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (floor_mul_div_bounds hn ht).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (floor_mul_div_bounds hn ht).2

/-- Near `0` and `1` the binary entropy is small: if `0 ≤ a ≤ 1/2` and `p ∈ [0,1]` lies in
`[0,a]` or in `[1-a,1]`, then `H p ≤ H a`. -/
theorem binEntropy_le_of_near_boundary {a p : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2)
    (hp : p ∈ Icc (0 : ℝ) 1) (hpa : p ≤ a ∨ 1 - a ≤ p) :
    Real.binEntropy p ≤ Real.binEntropy a := by
  have h2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rcases hpa with hpa | hpa
  · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp.1, by linarith⟩ ⟨ha0, by linarith⟩ hpa
  · rw [← Real.binEntropy_one_sub a]
    exact Real.binEntropy_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, hp.2⟩ hpa

/-- For every `ε > 0` there is `η ∈ (0, 1/4]` with `H (2η) < ε`. -/
theorem exists_binEntropy_two_mul_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ Real.binEntropy (2 * η) < ε := by
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1
    (Real.binEntropy_continuous.continuousAt : ContinuousAt Real.binEntropy 0) ε hε
  have hpos : 0 < min (1 / 4 : ℝ) (δ / 4) := lt_min (by norm_num) (by linarith)
  refine ⟨min (1 / 4) (δ / 4), hpos, min_le_left _ _, ?_⟩
  have h2 : dist (2 * min (1 / 4 : ℝ) (δ / 4)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith [min_le_right (1 / 4 : ℝ) (δ / 4)]
  have h3 := hδε h2
  rw [Real.dist_eq, Real.binEntropy_zero, sub_zero] at h3
  exact (le_abs_self _).trans_lt h3

/-! ### Almost monotone sequences -/

/-- **Almost monotone sequences converge.** If `x` is bounded above and
`x m - a m - m / n ≤ x n` for all `m, n ≥ 1`, where `a ≥ 0` and `a → 0`, then `x` converges;
the limit is the supremum of `x m - a m` over `m ≥ 1`. -/
theorem tendsto_of_almost_mono {x a : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, 1 ≤ n → x n ≤ C) (ha0 : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → x m - a m - m / n ≤ x n) :
    ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
  set S : Set ℝ := (fun m => x m - a m) '' Ici 1
  have hne : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
  have hbdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    have h1 := hC m hm
    have h2 := ha0 m
    linarith
  refine ⟨sSup S, tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · obtain ⟨_, ⟨m, hm, rfl⟩, hbm⟩ := exists_lt_of_lt_csSup hne hb
    have hlim : Tendsto (fun n : ℕ => x m - a m - m / n) atTop (𝓝 (x m - a m - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at hlim
    filter_upwards [hlim.eventually (eventually_gt_nhds hbm), eventually_ge_atTop 1]
      with n hn1 hn2
    exact hn1.trans_le (hx m n hm hn2)
  · have hlim : Tendsto (fun n => sSup S + a n) atTop (𝓝 (sSup S + 0)) :=
      tendsto_const_nhds.add ha
    rw [add_zero] at hlim
    filter_upwards [hlim.eventually (eventually_lt_nhds hb), eventually_ge_atTop 1]
      with n hn1 hn2
    have : x n - a n ≤ sSup S := le_csSup hbdd ⟨n, hn2, rfl⟩
    linarith

/-! ### Pointwise limits -/

variable {φ : ℕ → ℝ → ℝ}

/-- `φ n ≤ log 2` on `[0,1]`. -/
theorem IsShapeFamily.le_log_two (h : IsShapeFamily φ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : φ n t ≤ Real.log 2 :=
  (h.le_entropy n hn t ht).trans Real.binEntropy_le_log_two

/-- **Pointwise convergence** on `[0,1]`. At `t = 0` and `t = 1` the functions vanish; inside,
`compare` with `s = t` makes `n ↦ φ n t` almost monotone (`tendsto_of_almost_mono`). -/
theorem IsShapeFamily.exists_tendsto (h : IsShapeFamily φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ L : ℝ, Tendsto (fun n => φ n t) atTop (𝓝 L) := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := h.nonneg n hn 0 ht
    have h2 := h.le_entropy n hn 0 ht
    rw [mul_zero, Nat.floor_zero, Nat.cast_zero, zero_div, Real.binEntropy_zero] at h2
    linarith
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 := h.nonneg n hn 1 ht
    have h3 := h.le_entropy n hn 1 ht
    rw [mul_one, Nat.floor_natCast, div_self (Nat.cast_ne_zero.2 (by omega)),
      Real.binEntropy_one] at h3
    linarith
  obtain ⟨η, hη, hs⟩ : ∃ η : ℝ, 0 < η ∧ t ∈ Icc η (1 - η) :=
    ⟨min t (1 - t), lt_min h0 (by linarith), min_le_left _ _,
      by linarith [min_le_right t (1 - t)]⟩
  have ha : Tendsto (fun m : ℕ => 1 / (m : ℝ) / η) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).div_const η
    rwa [zero_div] at this
  refine tendsto_of_almost_mono (x := fun n => φ n t) (fun n hn => h.le_log_two hn ht)
    (fun m => div_nonneg (by positivity) hη.le) ha fun m n hm hn => ?_
  have := h.compare η t t m n hη hs ht hm hn
  rw [sub_self, abs_zero, zero_add] at this
  change φ m t - 1 / (m : ℝ) / η - m / n ≤ φ n t
  linarith

/-- A pointwise limit is nonnegative on `[0,1]`. -/
theorem IsShapeFamily.limit_nonneg (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ g t :=
  ge_of_tendsto (hg t ht) ((eventually_ge_atTop 1).mono fun n hn => h.nonneg n hn t ht)

/-- A pointwise limit is bounded by the binary entropy on `[0,1]`. -/
theorem IsShapeFamily.limit_le_binEntropy (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ Real.binEntropy t := by
  refine le_of_tendsto_of_tendsto (hg t ht)
    ((Real.binEntropy_continuous.tendsto t).comp (tendsto_floor_mul_div ht.1)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using h.le_entropy n hn t ht

/-- `compare` in the limit `n → ∞`. -/
theorem IsShapeFamily.sub_le_limit (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {η s t : ℝ} (hη : 0 < η) (hs : s ∈ Icc η (1 - η)) (ht : t ∈ Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) : φ m s - (|t - s| + 1 / m) / η ≤ g t := by
  have hlim : Tendsto (fun n : ℕ => φ m s - ((|t - s| + 1 / m) / η + m / n)) atTop
      (𝓝 (φ m s - ((|t - s| + 1 / m) / η + 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _))
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hg t ht) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using h.compare η s t m n hη hs ht hm hn

/-- One-sided Lipschitz bound; with both points in `[η, 1-η]` it gives
`|g s - g t| ≤ |s-t|/η` (`IsShapeFamily.abs_limit_sub_le`). -/
theorem IsShapeFamily.limit_sub_le (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {η s t : ℝ} (hη : 0 < η) (hs : s ∈ Icc η (1 - η)) (ht : t ∈ Icc (0 : ℝ) 1) :
    g s - |t - s| / η ≤ g t := by
  have hlim : Tendsto (fun m : ℕ => φ m s - (|t - s| + 1 / (m : ℝ)) / η) atTop
      (𝓝 (g s - (|t - s| + 0) / η)) :=
    (hg s (mem_Icc_zero_one_of_mem_Icc hη hs)).sub
      ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)).div_const η)
  rw [add_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with m hm using h.sub_le_limit hg hη hs ht hm

/-! ### Continuity of the limit -/

/-- Lipschitz bound with constant `1/η` on `[η, 1-η]`. -/
theorem IsShapeFamily.abs_limit_sub_le (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {η s t : ℝ} (hη : 0 < η) (hs : s ∈ Icc η (1 - η)) (ht : t ∈ Icc η (1 - η)) :
    |g s - g t| ≤ |s - t| / η := by
  have h1 := h.limit_sub_le hg hη hs (mem_Icc_zero_one_of_mem_Icc hη ht)
  have h2 := h.limit_sub_le hg hη ht (mem_Icc_zero_one_of_mem_Icc hη hs)
  rw [abs_sub_comm t s] at h1
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- A pointwise limit is continuous on `[η, 1-η]`. -/
theorem IsShapeFamily.limit_continuousOn_Icc (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {η : ℝ} (hη : 0 < η) : ContinuousOn g (Icc η (1 - η)) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε * η, by positivity, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  calc |g a - g b| ≤ |a - b| / η := h.abs_limit_sub_le hg hη ha hb
    _ < ε := by rwa [div_lt_iff₀ hη]

/-- At a point where `H` vanishes (`t = 0` or `t = 1`), a pointwise limit is continuous within
`[0,1]`: it is squeezed between `0` and `H`. -/
theorem IsShapeFamily.continuousWithinAt_of_binEntropy_eq_zero (h : IsShapeFamily φ)
    {g : ℝ → ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : Real.binEntropy t = 0) :
    ContinuousWithinAt g (Icc (0 : ℝ) 1) t := by
  have hgt : g t = 0 :=
    le_antisymm ((h.limit_le_binEntropy hg ht).trans h0.le) (h.limit_nonneg hg ht)
  have hH : Tendsto Real.binEntropy (𝓝[Icc (0 : ℝ) 1] t) (𝓝 (Real.binEntropy t)) :=
    Real.binEntropy_continuous.continuousWithinAt
  rw [h0] at hH
  rw [ContinuousWithinAt, hgt]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using h.limit_nonneg hg hs
  · filter_upwards [self_mem_nhdsWithin] with s hs using h.limit_le_binEntropy hg hs

/-- **Continuity of the limit** on `[0,1]`. -/
theorem IsShapeFamily.limit_continuousOn (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t))) :
    ContinuousOn g (Icc (0 : ℝ) 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact h.continuousWithinAt_of_binEntropy_eq_zero hg ht (by rw [← h0, Real.binEntropy_zero])
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact h.continuousWithinAt_of_binEntropy_eq_zero hg ht (by rw [h1, Real.binEntropy_one])
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < t ∧ t < 1 - η :=
    ⟨min t (1 - t) / 2, half_pos (lt_min h0 (by linarith)),
      by linarith [min_le_left t (1 - t), lt_min h0 (by linarith : 0 < 1 - t)],
      by linarith [min_le_right t (1 - t), lt_min h0 (by linarith : 0 < 1 - t)]⟩
  exact ((h.limit_continuousOn_Icc hg hη).continuousAt
    (Icc_mem_nhds hη1 hη2)).continuousWithinAt

/-! ### Uniform convergence -/

/-- **Uniform convergence on `[η, 1-η]`**, in `ε` form. The upper bound `φ n t ≤ g t + 1/(nη)`
is uniform at once. For the lower bound, every `s` has an `m_s` with `φ (m_s) s` close to `g s`;
`compare` spreads this to the ball of radius `ε η / 5` around `s` for all large `n`, and finitely
many balls cover the compact interval. -/
theorem IsShapeFamily.eventually_abs_sub_le_of_mem_Icc (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc η (1 - η), |φ n t - g t| ≤ ε := by
  -- the upper bound
  have hup : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc η (1 - η), φ n t - g t ≤ ε := by
    filter_upwards [eventually_ge_atTop 1, eventually_div_natCast_le (1 / η) hε]
      with n hn hnε t ht
    have := h.sub_le_limit hg hη ht (mem_Icc_zero_one_of_mem_Icc hη ht) hn
    rw [sub_self, abs_zero, zero_add, div_right_comm] at this
    linarith
  -- the lower bound
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 5 * δ = ε := ⟨ε / 5, by positivity, by ring⟩
  have hm : ∀ s ∈ Icc η (1 - η), ∃ m : ℕ, 1 ≤ m ∧ 1 / η / m ≤ δ ∧ g s - δ ≤ φ m s := by
    intro s hs
    have hlim := hg s (mem_Icc_zero_one_of_mem_Icc hη hs)
    obtain ⟨m, hm1, hm2, hm3⟩ := ((eventually_ge_atTop 1).and
      ((eventually_div_natCast_le (1 / η) hδ).and
        (hlim.eventually (eventually_gt_nhds (by linarith : g s - δ < g s))))).exists
    exact ⟨m, hm1, hm2, hm3.le⟩
  choose! M hM1 hM2 hM3 using hm
  obtain ⟨T, hTK, hcover⟩ := (isCompact_Icc : IsCompact (Icc η (1 - η))).elim_nhds_subcover
    (fun s => Metric.ball s (δ * η)) (fun s _ => Metric.ball_mem_nhds s (by positivity))
  have hlow : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc η (1 - η), g t - ε ≤ φ n t := by
    filter_upwards [eventually_ge_atTop 1,
      (T.eventually_all).2 fun s _ => eventually_div_natCast_le (M s : ℝ) hδ] with n hn hnT
    intro t ht
    obtain ⟨s, hsT, hts⟩ := mem_iUnion₂.1 (hcover ht)
    have hsK := hTK s hsT
    have hts' : |t - s| / η < δ := by
      rw [div_lt_iff₀ hη, ← Real.dist_eq]
      exact hts
    have hc := h.compare η s t (M s) n hη hsK (mem_Icc_zero_one_of_mem_Icc hη ht)
      (hM1 s hsK) hn
    rw [add_div] at hc
    have hgs := h.limit_sub_le hg hη ht (mem_Icc_zero_one_of_mem_Icc hη hsK)
    rw [abs_sub_comm s t] at hgs
    have h2 := hM2 s hsK
    rw [div_right_comm] at h2
    have h3 := hM3 s hsK
    have h4 := hnT s hsT
    linarith
  filter_upwards [hup, hlow] with n h1 h2 t ht
  exact abs_le.2 ⟨by linarith [h2 t ht], h1 t ht⟩

/-- Near the ends: for `0 < η ≤ 1/4`, `n ≥ 1` with `1/n ≤ η`, and `t ∈ [0,η] ∪ [1-η,1]`,
`φ n t ≤ H (2η)`. -/
theorem IsShapeFamily.le_binEntropy_of_near_boundary (h : IsShapeFamily φ) {η : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) {n : ℕ} (hn : 1 ≤ n) (hnη : 1 / (n : ℝ) ≤ η) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (htη : t ≤ η ∨ 1 - η ≤ t) :
    φ n t ≤ Real.binEntropy (2 * η) := by
  obtain ⟨hlo, hhi⟩ := floor_mul_div_bounds hn ht.1
  have hp0 : 0 ≤ (⌊(n : ℝ) * t⌋₊ : ℝ) / n := by positivity
  refine (h.le_entropy n hn t ht).trans (binEntropy_le_of_near_boundary (by linarith)
    (by linarith) ⟨hp0, by linarith [ht.2]⟩ ?_)
  rcases htη with htη | htη
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Near the ends the limit satisfies the same bound: `g t ≤ H (2η)` for
`t ∈ [0,η] ∪ [1-η,1]`. -/
theorem IsShapeFamily.limit_le_binEntropy_of_near_boundary (h : IsShapeFamily φ)
    {g : ℝ → ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (htη : t ≤ η ∨ 1 - η ≤ t) : g t ≤ Real.binEntropy (2 * η) := by
  refine (h.limit_le_binEntropy hg ht).trans
    (binEntropy_le_of_near_boundary (by linarith) (by linarith) ht ?_)
  rcases htη with htη | htη
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **The boundary zones**: for `0 < η ≤ 1/4`, `n ≥ 1` with `1/n ≤ η`, and
`t ∈ [0,η] ∪ [1-η,1]`, both `φ n t` and `g t` lie in `[0, H (2η)]`, so
`|φ n t - g t| ≤ H (2η)`. -/
theorem IsShapeFamily.abs_sub_le_of_near_boundary (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t)))
    {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) {n : ℕ} (hn : 1 ≤ n) (hnη : 1 / (n : ℝ) ≤ η)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htη : t ≤ η ∨ 1 - η ≤ t) :
    |φ n t - g t| ≤ Real.binEntropy (2 * η) := by
  have h1 := h.nonneg n hn t ht
  have h2 := h.le_binEntropy_of_near_boundary hη hη4 hn hnη ht htη
  have h3 := h.limit_nonneg hg ht
  have h4 := h.limit_le_binEntropy_of_near_boundary hg hη hη4 ht htη
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Uniform convergence on `[0,1]`.** Given `ε`, choose `η` with `H (2η) < ε`; use the uniform
convergence on `[η, 1-η]` and the boundary zones on the rest. -/
theorem IsShapeFamily.tendstoUniformlyOn (h : IsShapeFamily φ) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => φ n t) atTop (𝓝 (g t))) :
    TendstoUniformlyOn φ g atTop (Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hη4, hHη⟩ := exists_binEntropy_two_mul_lt hε
  filter_upwards [h.eventually_abs_sub_le_of_mem_Icc hg hη (half_pos hε),
    eventually_ge_atTop 1, eventually_div_natCast_le 1 hη] with n hint hn hnη t ht
  rw [Real.dist_eq, abs_sub_comm]
  by_cases hmid : t ∈ Icc η (1 - η)
  · linarith [hint t hmid]
  · have htη : t ≤ η ∨ 1 - η ≤ t := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hmid
      exact hmid.imp le_of_lt le_of_lt
    exact (h.abs_sub_le_of_near_boundary hg hη hη4 hn hnη ht htη).trans_lt hHη

/-- **The shape limit exists**: some `g` is the uniform limit of `φ` on `[0,1]`. -/
theorem IsShapeFamily.exists_tendstoUniformlyOn (h : IsShapeFamily φ) :
    ∃ g : ℝ → ℝ, TendstoUniformlyOn φ g atTop (Icc (0 : ℝ) 1) := by
  choose! g hg using fun t (ht : t ∈ Icc (0 : ℝ) 1) => h.exists_tendsto ht
  exact ⟨g, h.tendstoUniformlyOn hg⟩

end PlaceIt
