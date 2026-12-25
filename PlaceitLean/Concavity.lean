import PlaceitLean.Progress
import PlaceitLean.Inequalities

/-!
# PlaceIt: the shape function is concave

The research note (§2 item 1) states that the shape function `g`, the uniform limit of
`logV n t = (1/n) log V(n, ⌊n t⌋)` on `[0,1]` (`ShapeLimit`), is concave. Here this is proved
for every shape limit that is continuous on `[0,1]` (`concaveOn_of_continuousOn`).

**How.** Fix `s, t ∈ [0,1]` and `0 < λ < 1`. Split `n = p + q` with `p = ⌊λ n⌋` and put
`i = ⌊p s⌋`, `j = ⌊q t⌋`. The lower cut `V_mul_le` gives `V(p,i) · V(q,j) ≤ V(n, i+j)`; all three
values are at least `1` (`one_le_V`), so taking logarithms and dividing by `n`,

  `(p/n) · logV p s + (q/n) · logV q t ≤ logV n ((i+j)/n)`   (`concave_step`).

As `n → ∞`: `p/n → λ`, `q/n → 1-λ`, and `p, q → ∞`, so the left side tends to
`λ g(s) + (1-λ) g(t)`. On the right `(i+j)/n → λ s + (1-λ) t` inside `[0,1]`, so by uniform
convergence and the continuity of `g` (`TendstoUniformlyOn.tendsto_comp`) it tends to
`g(λ s + (1-λ) t)`. The inequality passes to the limit.

All helper lemmas start with `concave_`.
-/

namespace PlaceIt

open Filter Topology Set

/-! ## The lower cut in logarithmic form -/

/-- `m · logV m s = log V(m, ⌊m s⌋)`, also for `m = 0`. -/
theorem concave_mul_logV (m : ℕ) (s : ℝ) :
    (m : ℝ) * logV m s = Real.log ((V m ⌊(m : ℝ) * s⌋₊ : ℚ) : ℝ) := by
  unfold logV
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [V_zero]
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hm']

/-- `n · logV n (b/n) = log V(n, b)` for `n ≥ 1`. -/
theorem concave_mul_logV_div {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    (n : ℝ) * logV n ((b : ℝ) / n) = Real.log ((V n b : ℚ) : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfl : ⌊(n : ℝ) * ((b : ℝ) / n)⌋₊ = b := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hn', Nat.floor_natCast]
  rw [concave_mul_logV, hfl]

/-- `⌊m s⌋ ≤ m` for `s ∈ [0,1]`. -/
theorem concave_floor_mul_le (m : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ⌊(m : ℝ) * s⌋₊ ≤ m :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg m) hs.2)

/-- **Step 1.** The lower cut `V(p,i) · V(q,j) ≤ V(p+q, i+j)` with `i = ⌊p s⌋`, `j = ⌊q t⌋`,
after taking logarithms and dividing by `n = p + q`. -/
theorem concave_step {n p q : ℕ} (hpq : p + q = n) (hn : 1 ≤ n) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (p : ℝ) / n * logV p s + (q : ℝ) / n * logV q t ≤
      logV n (((⌊(p : ℝ) * s⌋₊ + ⌊(q : ℝ) * t⌋₊ : ℕ) : ℝ) / n) := by
  have hip := concave_floor_mul_le p hs
  have hjq := concave_floor_mul_le q ht
  have h1 : V p ⌊(p : ℝ) * s⌋₊ * V q ⌊(q : ℝ) * t⌋₊ ≤
      V n (⌊(p : ℝ) * s⌋₊ + ⌊(q : ℝ) * t⌋₊) := by
    have := V_mul_le p q ⌊(p : ℝ) * s⌋₊ ⌊(q : ℝ) * t⌋₊
    rwa [hpq] at this
  have hVp : (1 : ℝ) ≤ ((V p ⌊(p : ℝ) * s⌋₊ : ℚ) : ℝ) := by exact_mod_cast one_le_V hip
  have hVq : (1 : ℝ) ≤ ((V q ⌊(q : ℝ) * t⌋₊ : ℚ) : ℝ) := by exact_mod_cast one_le_V hjq
  have hVp' := lt_of_lt_of_le one_pos hVp
  have hVq' := lt_of_lt_of_le one_pos hVq
  have h2 : ((V p ⌊(p : ℝ) * s⌋₊ : ℚ) : ℝ) * ((V q ⌊(q : ℝ) * t⌋₊ : ℚ) : ℝ) ≤
      ((V n (⌊(p : ℝ) * s⌋₊ + ⌊(q : ℝ) * t⌋₊) : ℚ) : ℝ) := by exact_mod_cast h1
  have h3 := Real.log_le_log (mul_pos hVp' hVq') h2
  rw [Real.log_mul hVp'.ne' hVq'.ne', ← concave_mul_logV p s, ← concave_mul_logV q t,
    ← concave_mul_logV_div hn] at h3
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hn']
  linarith

/-! ## Limits -/

/-- If `a n / n → α` with `a n ≥ 0`, then also `⌊a n⌋ / n → α`. -/
theorem concave_tendsto_floor_div {a : ℕ → ℝ} {α : ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => (⌊a n⌋₊ : ℝ) / n) atTop (𝓝 α) := by
  have h1 := h.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h (fun n => ?_) (fun n => ?_)
  · change a n / n - 1 / n ≤ (⌊a n⌋₊ : ℝ) / n
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (a n)])
      (Nat.cast_nonneg n)
  · change (⌊a n⌋₊ : ℝ) / n ≤ a n / n
    exact div_le_div_of_nonneg_right (Nat.floor_le (ha n)) (Nat.cast_nonneg n)

/-- The concavity inequality for `0 < l < 1`. -/
theorem concave_main {g : ℝ → ℝ} (hg : ShapeLimit g) (hc : ContinuousOn g (Icc (0 : ℝ) 1))
    {s t l : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hl0 : 0 < l) (hl1 : l < 1) :
    l * g s + (1 - l) * g t ≤ g (l * s + (1 - l) * t) := by
  have hg' : TendstoUniformlyOn (fun n t => logV n t) g atTop (Icc (0 : ℝ) 1) := hg
  -- the split `n = p n + (n - p n)` with `p n = ⌊l n⌋`
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ n, p n = ⌊l * n⌋₊ := ⟨_, fun _ => rfl⟩
  have hpn : ∀ n : ℕ, (p n : ℝ) ≤ l * n := fun n => by
    rw [hp]
    exact Nat.floor_le (mul_nonneg hl0.le (Nat.cast_nonneg n))
  have hpn' : ∀ n : ℕ, l * n + -1 ≤ (p n : ℝ) := fun n => by
    have := Nat.lt_floor_add_one (l * n)
    rw [hp]
    linarith
  have hpleN : ∀ n, p n ≤ n := fun n => by
    have h1 : (p n : ℝ) ≤ n := (hpn n).trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hl1.le)
    exact_mod_cast h1
  have hqcast : ∀ n, ((n - p n : ℕ) : ℝ) = n - p n := fun n => Nat.cast_sub (hpleN n)
  -- `p n / n → l`, `(n - p n) / n → 1 - l`
  have hpdiv : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 l) := by
    have h0 : Tendsto (fun n : ℕ => l * n / n) atTop (𝓝 l) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_assoc, div_self this, mul_one]
    refine (concave_tendsto_floor_div (a := fun n : ℕ => l * n)
      (fun n => mul_nonneg hl0.le (Nat.cast_nonneg n)) h0).congr fun n => ?_
    rw [hp]
  have hqdiv : Tendsto (fun n : ℕ => ((n - p n : ℕ) : ℝ) / n) atTop (𝓝 (1 - l)) := by
    refine (tendsto_const_nhds.sub hpdiv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hqcast, sub_div, div_self this]
  -- `p n → ∞`, `n - p n → ∞`
  have hptop : Tendsto p atTop atTop := by
    refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono hpn' ?_)
    exact tendsto_atTop_add_const_right _ (-1)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hl0)
  have hqtop : Tendsto (fun n => n - p n) atTop atTop := by
    refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun n => ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by linarith : (0 : ℝ) < 1 - l)))
    rw [hqcast]
    nlinarith [hpn n]
  -- the left side
  have hL : Tendsto (fun n : ℕ => (p n : ℝ) / n * logV (p n) s +
      ((n - p n : ℕ) : ℝ) / n * logV (n - p n) t) atTop (𝓝 (l * g s + (1 - l) * g t)) :=
    (hpdiv.mul ((hg'.tendsto_at hs).comp hptop)).add
      (hqdiv.mul ((hg'.tendsto_at ht).comp hqtop))
  -- the right side
  have hi : Tendsto (fun n : ℕ => (⌊(p n : ℝ) * s⌋₊ : ℝ) / n) atTop (𝓝 (l * s)) :=
    concave_tendsto_floor_div (a := fun n : ℕ => (p n : ℝ) * s)
      (fun n => mul_nonneg (Nat.cast_nonneg _) hs.1)
      ((hpdiv.mul_const s).congr fun n => by ring)
  have hj : Tendsto (fun n : ℕ => (⌊((n - p n : ℕ) : ℝ) * t⌋₊ : ℝ) / n) atTop
      (𝓝 ((1 - l) * t)) :=
    concave_tendsto_floor_div (a := fun n : ℕ => ((n - p n : ℕ) : ℝ) * t)
      (fun n => mul_nonneg (Nat.cast_nonneg _) ht.1)
      ((hqdiv.mul_const t).congr fun n => by ring)
  have hb : Tendsto (fun n : ℕ =>
      ((⌊(p n : ℝ) * s⌋₊ + ⌊((n - p n : ℕ) : ℝ) * t⌋₊ : ℕ) : ℝ) / n) atTop
      (𝓝 (l * s + (1 - l) * t)) :=
    (hi.add hj).congr fun n => by push_cast; ring
  have hu : l * s + (1 - l) * t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    constructor <;> nlinarith
  have hbmem : ∀ᶠ n : ℕ in atTop,
      ((⌊(p n : ℝ) * s⌋₊ + ⌊((n - p n : ℕ) : ℝ) * t⌋₊ : ℕ) : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := concave_floor_mul_le (p n) hs
    have h2 := concave_floor_mul_le (n - p n) ht
    have h3 := hpleN n
    refine ⟨by positivity, (div_le_one hn').mpr ?_⟩
    exact_mod_cast (by omega : ⌊(p n : ℝ) * s⌋₊ + ⌊((n - p n : ℕ) : ℝ) * t⌋₊ ≤ n)
  have hR : Tendsto (fun n : ℕ =>
      logV n (((⌊(p n : ℝ) * s⌋₊ + ⌊((n - p n : ℕ) : ℝ) * t⌋₊ : ℕ) : ℝ) / n)) atTop
      (𝓝 (g (l * s + (1 - l) * t))) :=
    hg'.tendsto_comp (hc _ hu) (tendsto_nhdsWithin_iff.mpr ⟨hb, hbmem⟩)
  -- pass to the limit
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := hpleN n
  exact concave_step (by omega) hn hs ht

/-! ## Concavity -/

/-- **The shape function is concave** on `[0,1]` (research note §2 item 1), for a shape limit
that is continuous on `[0,1]`. -/
theorem concaveOn_of_continuousOn {g : ℝ → ℝ} (hg : ShapeLimit g)
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) : ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases ha.lt_or_eq with ha' | rfl
  · rcases hb.lt_or_eq with hb' | rfl
    · obtain rfl : b = 1 - a := by linarith
      exact concave_main hg hc hx hy ha' (by linarith)
    · obtain rfl : a = 1 := by linarith
      simp
  · obtain rfl : b = 1 := by linarith
    simp

end PlaceIt
