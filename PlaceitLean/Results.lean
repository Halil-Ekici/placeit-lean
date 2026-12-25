import PlaceitLean.GameRecursion
import PlaceitLean.ShapeLimit
import PlaceitLean.Localization
import PlaceitLean.Concavity

/-!
# PlaceIt: what is proved, with the hypotheses discharged

This file contains no new mathematics; it puts the pieces together.

* `Localization.lean` and `Concavity.lean` prove localization and concavity for a shape limit
  `g` that is continuous on `[0,1]`. Every shape limit is continuous there
  (`ShapeLimit.continuousOn` in `ShapeLimit.lean`), so the continuity hypothesis is removed:
  `localization_of_shapeLimit`, `ShapeLimit.concaveOn`, and for the shape function itself
  `localization_shape`, `concaveOn_shape`.
* `Minimizers g` only depends on `g` on `[0,1]` (`minimizers_congr`) and a shape limit equals
  `shape` there, so the paper framework of `Progress.lean` is equivalent to its one remaining
  part (`paperFramework_iff_certifiedInterval`).
* The reduction to uniqueness now has no other hypothesis: `Uniqueness shape` answers the main
  question, both for the recursion (`mainQuestion_of_uniqueness_shape`) and for the game defined
  from its rules (`mainQuestionGame_of_uniqueness_shape`); the hardest box counts of the two are
  the same sets (`hardestGame_eq_hardest`).

Still not proved in Lean: `CertifiedInterval shape` (a certificate computed outside Lean) and
`Uniqueness shape` (the open problem).
-/

namespace PlaceIt

open Filter Topology Set

/-- **Localization** (research note §2 item 4) holds for every shape limit. -/
theorem localization_of_shapeLimit {g : ℝ → ℝ} (hg : ShapeLimit g) : Localization g :=
  localization_of_continuousOn hg hg.continuousOn

/-- Localization for the shape function. -/
theorem localization_shape : Localization shape :=
  localization_of_shapeLimit shapeLimit_shape

/-- The shape limit and localization hold for one and the same `g`. -/
theorem exists_shapeLimit_and_localization : ∃ g : ℝ → ℝ, ShapeLimit g ∧ Localization g :=
  ⟨shape, shapeLimit_shape, localization_shape⟩

/-- Every shape limit is concave on `[0,1]` (research note §2 item 1). -/
theorem ShapeLimit.concaveOn {g : ℝ → ℝ} (hg : ShapeLimit g) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) g :=
  concaveOn_of_continuousOn hg hg.continuousOn

/-- The shape function is concave on `[0,1]`. -/
theorem concaveOn_shape : ConcaveOn ℝ (Icc (0 : ℝ) 1) shape :=
  shapeLimit_shape.concaveOn

/-- `Minimizers g` only uses `g` on `[0,1]`. -/
theorem minimizers_congr {g g' : ℝ → ℝ} (h : EqOn g g' (Icc (0 : ℝ) 1)) :
    Minimizers g = Minimizers g' := by
  ext t
  simp only [Minimizers, F, mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hmin⟩
    refine ⟨ht, fun s hs => ?_⟩
    have := hmin s hs
    rwa [h ht, h hs] at this
  · rintro ⟨ht, hmin⟩
    refine ⟨ht, fun s hs => ?_⟩
    have := hmin s hs
    rwa [← h ht, ← h hs] at this

/-- With the shape limit and localization proved, the paper framework of `Progress.lean` is
equivalent to its one remaining part, the certified interval for the shape function.
(`CertifiedInterval` is a certificate outside Lean; it is not proved here.) -/
theorem paperFramework_iff_certifiedInterval : PaperFramework ↔ CertifiedInterval shape := by
  constructor
  · rintro ⟨g, hS, -, hC⟩
    unfold CertifiedInterval at hC ⊢
    rwa [← minimizers_congr hS.eqOn_shape]
  · exact fun hC => ⟨shape, shapeLimit_shape, localization_shape, hC⟩

/-- **Reduction to uniqueness** (research note §3), now with no other hypothesis: if the
minimizer of `F = g − H` for the shape function is unique, the main question has a positive
answer. `Uniqueness shape` is the open problem. -/
theorem mainQuestion_of_uniqueness_shape (hU : Uniqueness shape) : MainQuestion :=
  mainQuestion_of_uniqueness shape localization_shape hU

/-- The same for the game defined from its rules. -/
theorem mainQuestionGame_of_uniqueness_shape (hU : Uniqueness shape) : MainQuestionGame :=
  mainQuestionGame_iff_mainQuestion.mpr (mainQuestion_of_uniqueness_shape hU)

/-- The hardest box counts of the game and of the recursion are the same sets. -/
theorem hardestGame_eq_hardest (A : ℕ) : hardestGame A = hardest A := by
  unfold hardestGame hardest IsHardestGame IsHardest
  exact Finset.filter_congr fun B _ => by simp only [Game.winProb_eq_P]

end PlaceIt
