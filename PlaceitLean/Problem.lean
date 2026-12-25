import PlaceitLean.Game

/-!
# PlaceIt: the main question

`hardest A` is the set of box counts that make the game hardest for an optimal player (there
may be several). The main question: if `B*(A)` is chosen from this set for every `A`, does
`B*(A) / A` converge, to a limit that does not depend on the choice?

The numerical estimate is `c ≈ 0.69141956`. This is not a proof.
-/

namespace PlaceIt

open Filter Topology

/-- `P A B ≤ P A B'` for every `1 ≤ B' ≤ A`. This only compares values; the condition
`1 ≤ B ≤ A` is added by the filter in `hardest`. -/
def IsHardest (A B : ℕ) : Prop := ∀ B' ∈ Finset.Icc 1 A, P A B ≤ P A B'

instance (A : ℕ) : DecidablePred (IsHardest A) := fun _ => by unfold IsHardest; infer_instance

/-- The hardest box counts: the `1 ≤ B ≤ A` that minimize `P A B`. -/
def hardest (A : ℕ) : Finset ℕ := (Finset.Icc 1 A).filter (IsHardest A)

/-- For `A ≥ 1` there is at least one hardest box count, so `MainQuestion` is not vacuous. -/
theorem hardest_nonempty (A : ℕ) (hA : 1 ≤ A) : (hardest A).Nonempty := by
  obtain ⟨B, hB, hmin⟩ :=
    Finset.exists_min_image (Finset.Icc 1 A) (P A) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA⟩⟩
  exact ⟨B, Finset.mem_filter.mpr ⟨hB, hmin⟩⟩

/-- **Main question (open).** There is a `c` such that `B*(A) / A → c` for every choice of
hardest box counts. -/
def MainQuestion : Prop :=
  ∃ c : ℝ, ∀ Bs : ℕ → ℕ, (∀ A, 1 ≤ A → Bs A ∈ hardest A) →
    Tendsto (fun A => (Bs A : ℝ) / A) atTop (𝓝 c)

/-- The same condition, with the game value `Game.winProb`. -/
def IsHardestGame (A B : ℕ) : Prop :=
  ∀ B' ∈ Finset.Icc 1 A, Game.winProb A B ≤ Game.winProb A B'

instance (A : ℕ) : DecidablePred (IsHardestGame A) := fun _ => by
  unfold IsHardestGame; infer_instance

/-- The hardest box counts, computed with the game value. -/
def hardestGame (A : ℕ) : Finset ℕ := (Finset.Icc 1 A).filter (IsHardestGame A)

/-- The main question, stated with the rules of the game. -/
def MainQuestionGame : Prop :=
  ∃ c : ℝ, ∀ Bs : ℕ → ℕ, (∀ A, 1 ≤ A → Bs A ∈ hardestGame A) →
    Tendsto (fun A => (Bs A : ℝ) / A) atTop (𝓝 c)

/-- The recursion gives the game value (the first number splits the game into two smaller
copies of the game). Proved in Lean: `recursionMatchesGame` in `PlaceitLean.GameRecursion`. -/
def RecursionMatchesGame : Prop :=
  ∀ A B, 1 ≤ B → B ≤ A → Game.winProb A B = P A B

/-- If the recursion matches the game, the two forms of the main question agree. -/
theorem mainQuestionGame_iff (h : RecursionMatchesGame) :
    MainQuestionGame ↔ MainQuestion := by
  have hset : ∀ A, hardestGame A = hardest A := by
    intro A
    unfold hardestGame hardest IsHardestGame IsHardest
    apply Finset.filter_congr
    intro B hB
    have hB' := Finset.mem_Icc.mp hB
    constructor
    · intro hall B' hB''
      have := hall B' hB''
      have h2 := Finset.mem_Icc.mp hB''
      rwa [h A B hB'.1 hB'.2, h A B' h2.1 h2.2] at this
    · intro hall B' hB''
      have := hall B' hB''
      have h2 := Finset.mem_Icc.mp hB''
      rwa [h A B hB'.1 hB'.2, h A B' h2.1 h2.2]
  unfold MainQuestionGame MainQuestion
  simp only [hset]

end PlaceIt
