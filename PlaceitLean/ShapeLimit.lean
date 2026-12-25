import PlaceitLean.ShapeBounds
import PlaceitLean.UniformLimit

/-!
# PlaceIt: the shape limit

This file proves the **shape limit** of the research note (§2 item 1): `(1/n) · log V(n, ⌊n t⌋)`
(`logV`, from `Progress.lean`) converges uniformly on `[0,1]`.

* `isShapeFamily_logV`: `logV` satisfies the hypotheses `IsShapeFamily` of `UniformLimit.lean`.
  The three fields are the bounds of `ShapeBounds.lean`: `logV_nonneg`, `logV_le_binEntropy`
  and the two-point comparison `logV_compare`.
* `shape` is the pointwise limit (`limUnder`); `tendsto_logV_shape` says that it is one on
  `[0,1]`, and `shapeLimit_shape` that the limit is uniform, so `ShapeLimit shape` holds
  (`exists_shapeLimit`).
* Every shape limit `g` is the pointwise limit (`ShapeLimit.tendsto`), so the results of
  `UniformLimit.lean` apply to it: `g` is continuous on `[0,1]`, `0 ≤ g ≤ H` there
  (`H = Real.binEntropy`), and `g = shape` on `[0,1]` (`ShapeLimit.eqOn_shape`).
-/

namespace PlaceIt

open Filter Topology Set

/-- `logV` is a shape family: the three fields are `logV_nonneg`, `logV_le_binEntropy` and
`logV_compare`. -/
theorem isShapeFamily_logV : IsShapeFamily logV where
  nonneg n _ _ ht := logV_nonneg n ht
  le_entropy _ hn _ ht := logV_le_binEntropy hn ht
  compare _ _ _ _ _ hη hs ht hm hn := logV_compare hη hs ht hm hn

/-- The shape function `g` of the research note (§2 item 1), defined as the pointwise limit of
`(1/n) log V(n, ⌊n t⌋)`. Outside `[0,1]` its value has no meaning. -/
noncomputable def shape (t : ℝ) : ℝ := limUnder atTop (fun n => logV n t)

/-- On `[0,1]`, `logV n t` tends to `shape t`. -/
theorem tendsto_logV_shape {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => logV n t) atTop (𝓝 (shape t)) := by
  obtain ⟨L, hL⟩ := isShapeFamily_logV.exists_tendsto ht
  have hshape : shape t = L := hL.limUnder_eq
  rw [hshape]
  exact hL

/-- **Shape limit** (research note §2 item 1): the limit is uniform on `[0,1]`. -/
theorem shapeLimit_shape : ShapeLimit shape :=
  isShapeFamily_logV.tendstoUniformlyOn fun _ ht => tendsto_logV_shape ht

/-- A shape limit exists. -/
theorem exists_shapeLimit : ∃ g : ℝ → ℝ, ShapeLimit g :=
  ⟨shape, shapeLimit_shape⟩

/-- Every shape limit is the pointwise limit on `[0,1]`. -/
theorem ShapeLimit.tendsto {g : ℝ → ℝ} (hg : ShapeLimit g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto (fun n => logV n t) atTop (𝓝 (g t)) :=
  TendstoUniformlyOn.tendsto_at hg ht

/-- A shape limit is continuous on `[0,1]`. -/
theorem ShapeLimit.continuousOn {g : ℝ → ℝ} (hg : ShapeLimit g) :
    ContinuousOn g (Icc (0 : ℝ) 1) :=
  isShapeFamily_logV.limit_continuousOn fun _ ht => hg.tendsto ht

/-- `0 ≤ g` on `[0,1]` (research note §2 item 1). -/
theorem ShapeLimit.nonneg {g : ℝ → ℝ} (hg : ShapeLimit g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ g t :=
  isShapeFamily_logV.limit_nonneg (fun _ hs => hg.tendsto hs) ht

/-- `g ≤ H` on `[0,1]` (research note §2 item 1). -/
theorem ShapeLimit.le_binEntropy {g : ℝ → ℝ} (hg : ShapeLimit g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ Real.binEntropy t :=
  isShapeFamily_logV.limit_le_binEntropy (fun _ hs => hg.tendsto hs) ht

/-- A shape limit is unique on `[0,1]`. -/
theorem ShapeLimit.eqOn_shape {g : ℝ → ℝ} (hg : ShapeLimit g) : EqOn g shape (Icc (0 : ℝ) 1) :=
  fun _ ht => tendsto_nhds_unique (hg.tendsto ht) (tendsto_logV_shape ht)

end PlaceIt
