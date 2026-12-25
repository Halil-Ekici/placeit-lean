import PlaceitLean.Problem
import PlaceitLean.Basic

/-!
# PlaceIt: the recursion gives the game value

`Game.winProb A B`, defined from the rules of the game in `PlaceitLean.Game`, equals `P A B`
from the recursion in `PlaceitLean.Recursion`, for all `A` and `B` (`Game.winProb_eq_P`). Hence
`RecursionMatchesGame` holds and the two forms of the main question agree
(`mainQuestionGame_iff_mainQuestion`).

**How.** Let `S` be the set of numbers that have not arrived yet. The filled boxes cut the row
into segments; a segment with `c` empty boxes whose neighbours hold `lo < hi` can only be won with
the `n` numbers of `S` strictly between `lo` and `hi`. The segment product `segProd` multiplies
`V n c` over the segments (it is `0` if the filled boxes are not increasing). The claim, proved
by induction on the number `k` of steps left, is

  `value A k bs used = segProd S 0 0 bs / C(#S, k)`   (`Game.value_eq_segProd`).

The induction step is the step lemma `step_sum`: summed over the next number `x`, the best box
for `x` gives `(number of empty boxes) · segProd`. Its proof is an induction on the row. In a
segment with `c` empty boxes and `n` numbers, a number of rank `a` placed into the `i`-th empty
box gives `V a i · V (n-1-a) (c-1-i)`; summing over the ranks (`sum_rank`) gives the right side
of the recursion `V_rec`, that is `c · V n c`.
-/

namespace PlaceIt

open Finset

/-! ## The segment product -/

/-- `segProd S lo c bs` is the product of `V n c'` over the segments of the row
`List.replicate c none ++ bs` whose left neighbour holds `lo`: a segment with `c'` empty boxes
between the filled values `lo' < hi` (or above the last filled value) contributes `V n c'`, where
`n` is the number of elements of `S` strictly between `lo'` and `hi`. It is `0` if the filled
values are not strictly increasing. -/
def segProd (S : Finset ℕ) : ℕ → ℕ → Game.Boxes → ℚ
  | lo, c, [] => V (#{x ∈ S | lo < x}) c
  | lo, c, none :: bs => segProd S lo (c + 1) bs
  | lo, c, some y :: bs =>
      if lo < y then V (#{x ∈ S | lo < x ∧ x < y}) c * segProd S y 0 bs else 0

theorem segProd_nil (S : Finset ℕ) (lo c : ℕ) :
    segProd S lo c [] = V (#{x ∈ S | lo < x}) c := rfl

theorem segProd_none (S : Finset ℕ) (lo c : ℕ) (bs : Game.Boxes) :
    segProd S lo c (none :: bs) = segProd S lo (c + 1) bs := rfl

theorem segProd_some (S : Finset ℕ) (lo c y : ℕ) (bs : Game.Boxes) :
    segProd S lo c (some y :: bs) =
      if lo < y then V (#{x ∈ S | lo < x ∧ x < y}) c * segProd S y 0 bs else 0 := rfl

/-- (W1) The segment product is nonnegative. -/
theorem segProd_nonneg (S : Finset ℕ) (lo c : ℕ) (bs : Game.Boxes) : 0 ≤ segProd S lo c bs := by
  induction bs generalizing lo c with
  | nil => exact V_nonneg _ _
  | cons o bs ih =>
    rcases o with _ | y
    · exact ih lo (c + 1)
    · rw [segProd_some]
      split_ifs
      · exact mul_nonneg (V_nonneg _ _) (ih y 0)
      · exact le_rfl

/-- (W2) Leading empty boxes only add to the counter. -/
theorem segProd_replicate (S : Finset ℕ) (lo c m : ℕ) (bs : Game.Boxes) :
    segProd S lo c (List.replicate m none ++ bs) = segProd S lo (c + m) bs := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, segProd_none, ih,
      show c + 1 + m = c + (m + 1) by omega]

theorem filter_eq_filter_of_iff {S T : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ x, p x → (x ∈ S ↔ x ∈ T)) : S.filter p = T.filter p := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(h x h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h x h2).2 h1, h2⟩⟩

/-- (W3) The segment product only depends on the part of `S` above `lo`. -/
theorem segProd_congr {S T : Finset ℕ} (lo c : ℕ) (bs : Game.Boxes)
    (h : ∀ x, lo < x → (x ∈ S ↔ x ∈ T)) : segProd S lo c bs = segProd T lo c bs := by
  induction bs generalizing lo c with
  | nil => rw [segProd_nil, segProd_nil, filter_eq_filter_of_iff h]
  | cons o bs ih =>
    rcases o with _ | y
    · exact ih lo (c + 1) h
    · rw [segProd_some, segProd_some]
      split_ifs with hy
      · rw [filter_eq_filter_of_iff (fun x hx => h x hx.1),
          ih y 0 (fun x hx => h x (hy.trans hx))]
      · rfl

/-! ## Empty boxes -/

theorem emptyIdx_nil : Game.emptyIdx [] = [] := rfl

/-- (E1) The empty boxes of `none :: bs`. -/
theorem emptyIdx_none (bs : Game.Boxes) :
    Game.emptyIdx (none :: bs) = 0 :: (Game.emptyIdx bs).map (· + 1) := by
  simp [Game.emptyIdx, List.range_succ_eq_map, List.filter_map, Function.comp_def]

/-- (E1) The empty boxes of `some y :: bs`. -/
theorem emptyIdx_some (y : ℕ) (bs : Game.Boxes) :
    Game.emptyIdx (some y :: bs) = (Game.emptyIdx bs).map (· + 1) := by
  simp [Game.emptyIdx, List.range_succ_eq_map, List.filter_map, Function.comp_def]

/-- (E4) The empty boxes of `List.replicate c none ++ bs`. -/
theorem emptyIdx_replicate (c : ℕ) (bs : Game.Boxes) :
    Game.emptyIdx (List.replicate c none ++ bs) =
      List.range c ++ (Game.emptyIdx bs).map (c + ·) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ, List.cons_append, emptyIdx_none, ih, List.range_succ_eq_map]
    simp only [List.map_append, List.map_map, List.cons_append, Function.comp_def]
    congr 2
    apply List.map_congr_left
    intro i _
    omega

/-- (E3) Filling an empty box lowers the number of empty boxes by one. -/
theorem count_set_of_mem_emptyIdx (x : ℕ) :
    ∀ (bs : Game.Boxes) (i : ℕ), i ∈ Game.emptyIdx bs →
      (bs.set i (some x)).count none + 1 = bs.count none := by
  intro bs
  induction bs with
  | nil => intro i hi; simp [emptyIdx_nil] at hi
  | cons o bs ih =>
    intro i hi
    rcases o with _ | y
    · rw [emptyIdx_none, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨j, hj, rfl⟩
      · simp
      · simp [ih j hj]
    · rw [emptyIdx_some, List.mem_map] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simp [ih j hj]

/-- (W4) A number that is too small kills the product. -/
theorem segProd_set_eq_zero (S : Finset ℕ) {x : ℕ} :
    ∀ (bs : Game.Boxes) (lo c i : ℕ), x ≤ lo → i ∈ Game.emptyIdx bs →
      segProd S lo c (bs.set i (some x)) = 0 := by
  intro bs
  induction bs with
  | nil => intro lo c i _ hi; simp [emptyIdx_nil] at hi
  | cons o bs ih =>
    intro lo c i hx hi
    rcases o with _ | z
    · rw [emptyIdx_none, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨j, hj, rfl⟩
      · rw [List.set_cons_zero, segProd_some, ite_eq_right (by omega)]
      · rw [List.set_cons_succ, segProd_none, ih lo (c + 1) j hx hj]
    · rw [emptyIdx_some, List.mem_map] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [List.set_cons_succ, segProd_some]
      split_ifs with hz
      · rw [ih z 0 j (by omega) hj, mul_zero]
      · rfl

/-- (W5) The segment product of a full row. -/
theorem segProd_full (S : Finset ℕ) :
    ∀ (bs : Game.Boxes) (lo : ℕ), none ∉ bs →
      segProd S lo 0 bs = if Game.isWin (some lo :: bs) then 1 else 0 := by
  intro bs
  induction bs with
  | nil => intro lo _; rw [segProd_nil, V_zero]; rfl
  | cons o bs ih =>
    intro lo h
    rcases o with _ | y
    · exact absurd List.mem_cons_self h
    · have h' : none ∉ bs := fun hm => h (List.mem_cons_of_mem _ hm)
      rw [segProd_some, V_zero, one_mul, ih y h',
        show Game.isWin (some lo :: some y :: bs) =
          (decide (lo < y) && Game.isWin (some y :: bs)) from rfl]
      by_cases hy : lo < y <;> simp [hy]

/-- (W5) The seed `0` on the left does not matter for a full row of positive numbers. -/
theorem isWin_some_zero (bs : Game.Boxes) (h1 : ∀ y, some y ∈ bs → 1 ≤ y) (h2 : none ∉ bs) :
    Game.isWin (some 0 :: bs) = Game.isWin bs := by
  rcases bs with _ | ⟨_ | y, r⟩
  · rfl
  · exact absurd List.mem_cons_self h2
  · have hy := h1 y List.mem_cons_self
    rw [show Game.isWin (some 0 :: some y :: r) =
      (decide (0 < y) && Game.isWin (some y :: r)) from rfl]
    simp [show 0 < y by omega]

/-! ## Placing a number -/

theorem replicate_append_set_lt (c i x : ℕ) (bs : Game.Boxes) (h : i < c) :
    (List.replicate c none ++ bs).set i (some x) =
      List.replicate i none ++ some x :: (List.replicate (c - 1 - i) none ++ bs) := by
  induction i generalizing c with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [List.replicate_succ]
  | succ i ih =>
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [List.replicate_succ, List.cons_append, List.set_cons_succ, ih c (by omega),
      show c + 1 - 1 - (i + 1) = c - 1 - i by omega]
    rfl

theorem replicate_append_set_add (c i x : ℕ) (bs : Game.Boxes) :
    (List.replicate c none ++ bs).set (c + i) (some x) =
      List.replicate c none ++ bs.set i (some x) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ, List.cons_append, show c + 1 + i = (c + i) + 1 by omega,
      List.set_cons_succ, ih, List.cons_append]

/-- The best value of placing `x` into an empty box of `List.replicate c none ++ bs`, measured
by the segment product with `x` removed from `S`. -/
def placeMax (S : Finset ℕ) (lo c : ℕ) (bs : Game.Boxes) (x : ℕ) : ℚ :=
  listMax ((Game.emptyIdx (List.replicate c none ++ bs)).map fun i =>
    segProd (S.erase x) lo 0 ((List.replicate c none ++ bs).set i (some x)))

theorem placeMax_zero (S : Finset ℕ) (lo : ℕ) (bs : Game.Boxes) (x : ℕ) :
    placeMax S lo 0 bs x =
      listMax ((Game.emptyIdx bs).map fun i => segProd (S.erase x) lo 0 (bs.set i (some x))) :=
  rfl

/-- (P1, P2) Placing into one of the leading boxes, or later. -/
theorem placeMax_eq (S : Finset ℕ) (lo c : ℕ) (bs : Game.Boxes) (x : ℕ) :
    placeMax S lo c bs x =
      max (listMax ((List.range c).map fun i =>
          if lo < x then
            V (#{z ∈ S.erase x | lo < z ∧ z < x}) i * segProd (S.erase x) x (c - 1 - i) bs
          else 0))
        (listMax ((Game.emptyIdx bs).map fun i =>
          segProd (S.erase x) lo c (bs.set i (some x)))) := by
  rw [placeMax, emptyIdx_replicate, List.map_append, listMax_append, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [replicate_append_set_lt c i x bs hi, segProd_replicate, segProd_some, zero_add,
      segProd_replicate, zero_add]
  · apply List.map_congr_left
    intro i _
    rw [Function.comp_apply, replicate_append_set_add, segProd_replicate, zero_add]

/-! ## Ranks -/

/-- Summing a function of the rank over a finite set of naturals. -/
theorem sum_rank (T : Finset ℕ) (f : ℕ → ℚ) :
    ∑ x ∈ T, f (#{z ∈ T | z < x}) = ∑ a ∈ range #T, f a := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hm m h)
    have e1 : (insert m s).filter (· < m) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl m), Finset.filter_true_of_mem hm]
    have e2 : ∑ x ∈ s, f (#{z ∈ insert m s | z < x}) = ∑ x ∈ s, f (#{z ∈ s | z < x}) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (hm x hx).le)]
    rw [Finset.sum_insert hms, Finset.card_insert_of_notMem hms, Finset.sum_range_succ, e1, e2,
      ih, add_comm]

/-- The number of elements above `x` in terms of the rank of `x`. -/
theorem card_filter_gt (T : Finset ℕ) {x : ℕ} (hx : x ∈ T) :
    #{z ∈ T | x < z} = #T - 1 - #{z ∈ T | z < x} := by
  have h1 := Finset.card_filter_add_card_filter_not (s := T) (fun z => z < x)
  have h2 : T.filter (fun z => ¬ z < x) = insert x (T.filter (fun z => x < z)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hz, h⟩
      rcases (not_lt.mp h).lt_or_eq with h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl h.symm
    · rintro (rfl | ⟨hz, h⟩)
      · exact ⟨hx, lt_irrefl _⟩
      · exact ⟨hz, not_lt.mpr h.le⟩
  have h3 : x ∉ T.filter (fun z => x < z) := by simp
  rw [h2, Finset.card_insert_of_notMem h3] at h1
  omega

/-! ## The step lemma -/

theorem placeMax_none (S : Finset ℕ) (lo c : ℕ) (bs : Game.Boxes) (x : ℕ) :
    placeMax S lo c (none :: bs) x = placeMax S lo (c + 1) bs x := by
  have e : List.replicate c none ++ none :: bs = List.replicate (c + 1) none ++ bs := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  unfold placeMax
  rw [e]

theorem listMax_map_eq_zero {α : Type*} (l : List α) (f : α → ℚ) (h : ∀ i ∈ l, f i = 0) :
    listMax (l.map f) = 0 :=
  listMax_eq_zero fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact (h i hi).le

/-- The step lemma in terms of `placeMax`: summed over the possible next numbers `x > lo`, the
best placement gives `(number of empty boxes) · segProd`. -/
theorem sum_placeMax (S : Finset ℕ) :
    ∀ (bs : Game.Boxes) (lo c : ℕ), (∀ y, some y ∈ bs → y ∉ S) →
      ∑ x ∈ S.filter (lo < ·), placeMax S lo c bs x =
        ((c + bs.count none : ℕ) : ℚ) * segProd S lo c bs := by
  intro bs
  induction bs with
  | nil =>
    intro lo c _
    rw [List.count_nil, add_zero, segProd_nil]
    set T := S.filter (lo < ·) with hT
    rw [V_rec, ← sum_rank T]
    apply Finset.sum_congr rfl
    intro x hx
    have hlx : lo < x := (Finset.mem_filter.mp hx).2
    have ha : #{z ∈ S.erase x | lo < z ∧ z < x} = #{z ∈ T | z < x} := by
      congr 1
      ext z
      simp only [hT, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hz⟩, h1, h2⟩
        exact ⟨⟨hz, h1⟩, h2⟩
      · rintro ⟨⟨hz, h1⟩, h2⟩
        exact ⟨⟨by omega, hz⟩, h1, h2⟩
    have hd : #{z ∈ S.erase x | x < z} = #T - 1 - #{z ∈ T | z < x} := by
      rw [← card_filter_gt T hx]
      congr 1
      ext z
      simp only [hT, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hz⟩, h⟩
        exact ⟨⟨hz, by omega⟩, h⟩
      · rintro ⟨⟨hz, _⟩, h⟩
        exact ⟨⟨by omega, hz⟩, h⟩
    rw [placeMax_eq, emptyIdx_nil, List.map_nil, listMax_nil, max_eq_left (listMax_nonneg _)]
    simp only [hlx, ↓reduceIte, segProd_nil, ha, hd]
  | cons o r ih =>
    intro lo c hS
    have hS' : ∀ y, some y ∈ r → y ∉ S := fun y hy => hS y (List.mem_cons_of_mem _ hy)
    rcases o with _ | y
    · simp only [placeMax_none]
      rw [ih lo (c + 1) hS', segProd_none, List.count_cons_self]
      push_cast
      ring
    · have hyS : y ∉ S := hS y List.mem_cons_self
      rw [List.count_cons_of_ne (by simp), segProd_some]
      by_cases hly : lo < y
      · rw [ite_eq_left hly]
        have ih' := ih y 0 hS'
        rw [zero_add] at ih'
        have e1 : (S.filter (lo < ·)).filter (· < y) = S.filter (fun z => lo < z ∧ z < y) := by
          rw [Finset.filter_filter]
        have e2 : (S.filter (lo < ·)).filter (fun x => ¬ x < y) = S.filter (y < ·) := by
          ext z
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hz, _⟩, h⟩
            exact ⟨hz, lt_of_le_of_ne (not_lt.mp h) (fun e => hyS (e ▸ hz))⟩
          · rintro ⟨hz, h⟩
            exact ⟨⟨hz, hly.trans h⟩, not_lt.mpr h.le⟩
        -- the numbers below `y`
        have sum1 : ∑ x ∈ S.filter (fun z => lo < z ∧ z < y), placeMax S lo c (some y :: r) x =
            (c : ℚ) * V (#{z ∈ S | lo < z ∧ z < y}) c * segProd S y 0 r := by
          set T := S.filter (fun z => lo < z ∧ z < y) with hT
          rw [V_rec, Finset.sum_mul, ← sum_rank T]
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨_, hlx, hxy⟩ : x ∈ S ∧ lo < x ∧ x < y := by
            rw [hT, Finset.mem_filter] at hx
            exact ⟨hx.1, hx.2.1, hx.2.2⟩
          have ha : #{z ∈ S.erase x | lo < z ∧ z < x} = #{z ∈ T | z < x} := by
            congr 1
            ext z
            simp only [hT, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hz⟩, h1, h2⟩
              exact ⟨⟨hz, h1, by omega⟩, h2⟩
            · rintro ⟨⟨hz, h1, _⟩, h2⟩
              exact ⟨⟨by omega, hz⟩, h1, h2⟩
          have hd : #{z ∈ S.erase x | x < z ∧ z < y} = #T - 1 - #{z ∈ T | z < x} := by
            rw [← card_filter_gt T hx]
            congr 1
            ext z
            simp only [hT, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hz⟩, h1, h2⟩
              exact ⟨⟨hz, by omega, h2⟩, h1⟩
            · rintro ⟨⟨hz, _, h2⟩, h1⟩
              exact ⟨⟨by omega, hz⟩, h1, h2⟩
          have hw : segProd (S.erase x) y 0 r = segProd S y 0 r := by
            apply segProd_congr
            intro z hz
            rw [Finset.mem_erase]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          rw [placeMax_eq, max_eq_left]
          · rw [← listMax_map_mul_right _ _ (segProd_nonneg S y 0 r)]
            congr 1
            apply List.map_congr_left
            intro i _
            simp only [hlx, hxy, ↓reduceIte, segProd_some, ha, hd, hw, mul_assoc]
          · refine le_trans (le_of_eq (listMax_map_eq_zero _ _ ?_)) (listMax_nonneg _)
            intro i hi
            rw [emptyIdx_some, List.mem_map] at hi
            obtain ⟨j, hj, rfl⟩ := hi
            rw [List.set_cons_succ, segProd_some, ite_eq_left hly,
              segProd_set_eq_zero _ r y 0 j hxy.le hj, mul_zero]
        -- the numbers above `y`
        have sum2 : ∑ x ∈ S.filter (y < ·), placeMax S lo c (some y :: r) x =
            V (#{z ∈ S | lo < z ∧ z < y}) c * ((r.count none : ℚ) * segProd S y 0 r) := by
          rw [← ih', Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          have hyx : y < x := (Finset.mem_filter.mp hx).2
          have hlx : lo < x := hly.trans hyx
          have hn : #{z ∈ S.erase x | lo < z ∧ z < y} = #{z ∈ S | lo < z ∧ z < y} := by
            congr 1
            ext z
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hz⟩, h⟩
              exact ⟨hz, h⟩
            · rintro ⟨hz, h1, h2⟩
              exact ⟨⟨by omega, hz⟩, h1, h2⟩
          rw [placeMax_eq, max_eq_right, placeMax_zero,
            ← listMax_map_mul_left _ _ (V_nonneg _ _), emptyIdx_some, List.map_map]
          · congr 1
            apply List.map_congr_left
            intro i _
            simp only [Function.comp_apply, List.set_cons_succ, segProd_some, hly, ↓reduceIte,
              hn]
          · refine le_trans (le_of_eq (listMax_map_eq_zero _ _ ?_)) (listMax_nonneg _)
            intro i _
            simp only [hlx, ↓reduceIte, segProd_some, show ¬ x < y by omega, mul_zero]
        rw [← Finset.sum_filter_add_sum_filter_not _ (· < y), e1, e2, sum1, sum2]
        push_cast
        ring
      · rw [ite_eq_right hly, mul_zero]
        apply Finset.sum_eq_zero
        intro x hx
        have hlx : lo < x := (Finset.mem_filter.mp hx).2
        rw [placeMax_eq, listMax_map_eq_zero, listMax_map_eq_zero, max_self]
        · intro i hi
          rw [emptyIdx_some, List.mem_map] at hi
          obtain ⟨j, _, rfl⟩ := hi
          rw [List.set_cons_succ, segProd_some, ite_eq_right hly]
        · intro i _
          simp only [hlx, ↓reduceIte, segProd_some, show ¬ x < y by omega, mul_zero]

/-- **Step lemma.** Summed over the possible next numbers `x > lo`, the best placement of `x`
gives `(c + number of empty boxes of bs) · segProd S lo c bs`. -/
theorem step_sum (S : Finset ℕ) (bs : Game.Boxes) (lo c : ℕ)
    (hS : ∀ y, some y ∈ bs → y ∉ S) :
    ∑ x ∈ S.filter (lo < ·),
        listMax ((Game.emptyIdx (List.replicate c none ++ bs)).map fun i =>
          segProd (S.erase x) lo 0 ((List.replicate c none ++ bs).set i (some x)))
      = ((c + bs.count none : ℕ) : ℚ) * segProd S lo c bs :=
  sum_placeMax S bs lo c hS

/-! ## The value of a state -/

/-- `(1/N) · ((k+1) · w / C(N-1, k)) = w / C(N, k+1)`, also when a binomial coefficient is `0`. -/
theorem choose_step (N k : ℕ) (w : ℚ) :
    1 / (N : ℚ) * (((k + 1 : ℕ) : ℚ) * w / ((N - 1).choose k : ℚ)) =
      w / (N.choose (k + 1) : ℚ) := by
  rcases N with _ | M
  · simp
  · have h := Nat.add_one_mul_choose_eq M k
    rw [Nat.add_sub_cancel]
    by_cases h0 : M.choose k = 0
    · have h1 : (M + 1).choose (k + 1) = 0 := by
        rw [h0, mul_zero] at h
        rcases Nat.mul_eq_zero.mp h.symm with h' | h'
        · exact h'
        · omega
      simp [h0, h1]
    · have hq : ((M : ℚ) + 1) * (M.choose k : ℚ) =
          ((M + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
        exact_mod_cast h
      have hc : ((M + 1).choose (k + 1) : ℚ) ≠ 0 := by
        intro hc
        rw [hc, zero_mul] at hq
        have : (M.choose k : ℚ) = 0 := by
          rcases mul_eq_zero.mp hq with h' | h'
          · linarith
          · exact h'
        exact h0 (by exact_mod_cast this)
      have hc' : (M.choose k : ℚ) ≠ 0 := by exact_mod_cast h0
      push_cast
      field_simp
      linear_combination (-w) * hq

/-- **The value of a state** of the game, by induction on the number `k` of steps left: it is
the segment product for the numbers `S` that have not arrived, divided by `C(#S, k)`. -/
theorem Game.value_eq_segProd (A : ℕ) : ∀ (k : ℕ) (bs : Game.Boxes) (used : List ℕ),
    bs.count none = k → (∀ y, some y ∈ bs → y ∈ used) → (∀ y ∈ used, 1 ≤ y) →
    Game.value A k bs used =
      segProd ((Finset.Icc 1 A).filter (· ∉ used)) 0 0 bs /
        ((#((Finset.Icc 1 A).filter (· ∉ used))).choose k : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro bs used hk hbs hused
    have hn : none ∉ bs := List.count_eq_zero.mp hk
    rw [Game.value, Nat.choose_zero_right, Nat.cast_one, div_one, segProd_full _ bs 0 hn,
      isWin_some_zero bs (fun y hy => hused y (hbs y hy)) hn]
  | succ k ih =>
    intro bs used hk hbs hused
    set S := (Finset.Icc 1 A).filter (· ∉ used) with hS
    set avail := (List.range' 1 A).filter (fun x => x ∉ used) with havail
    have hval : Game.value A (k + 1) bs used =
        (1 / (avail.length : ℚ)) *
          (avail.map fun x =>
            listMax ((Game.emptyIdx bs).map fun i =>
              Game.value A k (bs.set i (some x)) (x :: used))).sum := rfl
    have hnd : avail.Nodup := List.Nodup.filter _ (List.nodup_range' (s := 1) (n := A))
    have hfin : avail.toFinset = S := by
      ext x
      simp only [havail, hS, List.mem_toFinset, List.mem_filter, List.mem_range'_1,
        Finset.mem_filter, Finset.mem_Icc, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
    have hlen : avail.length = #S := by rw [← hfin, List.toFinset_card_of_nodup hnd]
    have hsum : (avail.map fun x =>
          listMax ((Game.emptyIdx bs).map fun i =>
            Game.value A k (bs.set i (some x)) (x :: used))).sum =
        ∑ x ∈ S, placeMax S 0 0 bs x / ((#S - 1).choose k : ℚ) := by
      rw [← List.sum_toFinset _ hnd, hfin]
      apply Finset.sum_congr rfl
      intro x hx
      have hxS := Finset.mem_filter.mp hx
      have hSx : (Finset.Icc 1 A).filter (· ∉ x :: used) = S.erase x := by
        ext z
        simp only [hS, Finset.mem_filter, Finset.mem_erase, List.mem_cons]
        tauto
      rw [placeMax_zero, ← listMax_map_div_right _ _ (Nat.cast_nonneg _)]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hcount : (bs.set i (some x)).count none = k := by
        have := count_set_of_mem_emptyIdx x bs i hi
        omega
      have hfilled : ∀ y, some y ∈ bs.set i (some x) → y ∈ x :: used := by
        intro y hy
        rcases List.mem_or_eq_of_mem_set hy with h | h
        · exact List.mem_cons_of_mem _ (hbs y h)
        · rw [Option.some.inj h]
          exact List.mem_cons_self
      have hpos : ∀ y ∈ x :: used, 1 ≤ y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (Finset.mem_Icc.mp hxS.1).1
        · exact hused y hy
      rw [ih (bs.set i (some x)) (x :: used) hcount hfilled hpos, hSx,
        Finset.card_erase_of_mem hx]
    have hS0 : S.filter (0 < ·) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
      omega
    have hstep := sum_placeMax S bs 0 0
      (fun y hy hyS => (Finset.mem_filter.mp hyS).2 (hbs y hy))
    rw [hS0, zero_add, hk] at hstep
    rw [hval, hsum, ← Finset.sum_div, hstep, hlen]
    exact choose_step (#S) k (segProd S 0 0 bs)

/-! ## The game value -/

/-- **The recursion gives the game value**, for all `A` and `B`. -/
theorem Game.winProb_eq_P (A B : ℕ) : Game.winProb A B = P A B := by
  have h := Game.value_eq_segProd A B (List.replicate B none) [] (by simp) (by simp) (by simp)
  have hS : (Finset.Icc 1 A).filter (· ∉ ([] : List ℕ)) = Finset.Icc 1 A :=
    Finset.filter_true_of_mem (by simp)
  rw [hS, Nat.card_Icc, Nat.add_sub_cancel] at h
  have hpos : (Finset.Icc 1 A).filter (0 < ·) = Finset.Icc 1 A := by
    apply Finset.filter_true_of_mem
    intro x hx
    have := (Finset.mem_Icc.mp hx).1
    omega
  unfold Game.winProb P
  rw [h, show List.replicate B none = List.replicate B none ++ [] from (List.append_nil _).symm,
    segProd_replicate, zero_add, segProd_nil, hpos, Nat.card_Icc, Nat.add_sub_cancel]

/-- `RecursionMatchesGame` (stated in `Problem.lean`) holds. -/
theorem recursionMatchesGame : RecursionMatchesGame := fun A B _ _ => Game.winProb_eq_P A B

/-- The two forms of the main question agree, with no hypothesis. -/
theorem mainQuestionGame_iff_mainQuestion : MainQuestionGame ↔ MainQuestion :=
  mainQuestionGame_iff recursionMatchesGame

end PlaceIt
