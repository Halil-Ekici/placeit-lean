import PlaceitLean.Problem

/-!
# PlaceIt: progress so far

This file states the main research results as **exact Lean propositions**.

* Each `def … : Prop` is the precise statement of a claim. Its docstring gives the status:
  proved in Lean (in a later file, named in the docstring), certified (outward-rounded
  computation outside Lean), or open. **None of them is proved in this file**; it only makes
  exact what is claimed. `ShapeLimit` (for the shape function `shape`) and `Localization` are
  proved in `PlaceitLean.ShapeLimit` and `PlaceitLean.Results`. `CertifiedInterval` and
  `Uniqueness` are **not proved in Lean**.
* Statements written as `theorem` are proved in Lean. The main one is the logical reduction:
  localization and uniqueness together answer the main question (`limit_of_uniqueness`).

Notation: `g` is the shape function, `H` the binary entropy (`Real.binEntropy` in Mathlib,
natural log), `F = g − H`, `M = argmin F` (`Minimizers g`).
-/

namespace PlaceIt

open Filter Topology

/-- `(1/n) · log V(n, ⌊n t⌋)`. -/
noncomputable def logV (n : ℕ) (t : ℝ) : ℝ := Real.log ((V n ⌊(n : ℝ) * t⌋₊ : ℚ) : ℝ) / n

/-- **Shape limit**: `g` is the uniform limit of `logV n` on `[0,1]`. Proved in Lean: such a `g`
exists (`shapeLimit_shape` in `PlaceitLean.ShapeLimit`), and every such `g` is continuous on
`[0,1]` with `0 ≤ g ≤ H` there (same file) and concave there (`ShapeLimit.concaveOn` in
`PlaceitLean.Results`). The archived paper proof also gives the error `O(√(log n / n))`; this
rate is not proved in Lean. -/
def ShapeLimit (g : ℝ → ℝ) : Prop :=
  TendstoUniformlyOn (fun n t => logV n t) g atTop (Set.Icc 0 1)

/-- `F = g − H`. When `g` is the shape function, `F t` is the limit of `(1/n) log P(n, ⌊nt⌋)`
for `t ∈ [0,1]`. -/
noncomputable def F (g : ℝ → ℝ) (t : ℝ) : ℝ := g t - Real.binEntropy t

/-- `M = argmin F` on `[0,1]`. -/
def Minimizers (g : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ Set.Icc 0 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, F g t ≤ F g s}

/-- **Localization**: `M` is nonempty, and every choice of hardest box ratios approaches `M`, in
the sense that the distance to `M` tends to `0`. Proved in Lean for every `g` with
`ShapeLimit g`: `localization_of_shapeLimit` in `PlaceitLean.Results`. Nonemptiness is part of
the statement because in Mathlib the distance to `∅` is `0`. For the shape function `M` is also
closed (a paper argument, not a Lean theorem), so this says that every limit point lies in
`M`. -/
def Localization (g : ℝ → ℝ) : Prop :=
  (Minimizers g).Nonempty ∧
  ∀ Bs : ℕ → ℕ, (∀ A, 1 ≤ A → Bs A ∈ hardest A) →
    Tendsto (fun A => Metric.infDist ((Bs A : ℝ) / A) (Minimizers g)) atTop (𝓝 0)

/-- **Certified interval** (certificate: binary80 tables for `n ≤ 12000` with outward rounding
and a proved error factor `1 + 10⁻⁸`): `M ⊆ (0.690848, 0.691988)`. On its own this does not say
that `M` is nonempty; `Localization` does. -/
def CertifiedInterval (g : ℝ → ℝ) : Prop :=
  Minimizers g ⊆ Set.Ioo (0.690848 : ℝ) 0.691988

/-- **Uniqueness** (OPEN, the main open problem): `M` is a single point. -/
def Uniqueness (g : ℝ → ℝ) : Prop := ∃ c, Minimizers g = {c}

/-- The framework of the research note (§2: shape limit, localization, certified interval) as
one proposition. **Not proved in Lean**: the shape limit and localization are proved, but the
certified interval is a computation outside Lean. What is left is exactly `CertifiedInterval`
for the shape function (`paperFramework_iff_certifiedInterval` in `PlaceitLean.Results`). -/
def PaperFramework : Prop :=
  ∃ g, ShapeLimit g ∧ Localization g ∧ CertifiedInterval g

/-- **Reduction, proved in Lean.** Localization and uniqueness answer the main question; with the
certified interval, the limit lies in `(0.690848, 0.691988)`. -/
theorem limit_of_uniqueness (g : ℝ → ℝ) (hL : Localization g) (hC : CertifiedInterval g)
    (hU : Uniqueness g) :
    ∃ c ∈ Set.Ioo (0.690848 : ℝ) 0.691988, ∀ Bs : ℕ → ℕ,
      (∀ A, 1 ≤ A → Bs A ∈ hardest A) → Tendsto (fun A => (Bs A : ℝ) / A) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := hU
  refine ⟨c, hC (hc ▸ Set.mem_singleton c), fun Bs hBs => ?_⟩
  have h := hL.2 Bs hBs
  simp only [hc, Metric.infDist_singleton] at h
  exact tendsto_iff_dist_tendsto_zero.mpr h

/-- The same reduction without the interval: localization and uniqueness answer the main
question. -/
theorem mainQuestion_of_uniqueness (g : ℝ → ℝ) (hL : Localization g) (hU : Uniqueness g) :
    MainQuestion := by
  obtain ⟨c, hc⟩ := hU
  refine ⟨c, fun Bs hBs => ?_⟩
  have h := hL.2 Bs hBs
  simp only [hc, Metric.infDist_singleton] at h
  exact tendsto_iff_dist_tendsto_zero.mpr h

/-- If the paper framework holds, uniqueness is sufficient for the main question.
Whether it is necessary is not known. -/
theorem mainQuestion_of_framework (hP : PaperFramework)
    (hU : ∀ g, ShapeLimit g → Uniqueness g) : MainQuestion := by
  obtain ⟨g, hS, hL, -⟩ := hP
  exact mainQuestion_of_uniqueness g hL (hU g hS)

end PlaceIt
