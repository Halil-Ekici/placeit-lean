# Final check before push: Gemini 4 Neon (28 November 2026)

Reviewer: Gemini 4 Neon, effort high, plan mode, sandboxed. Input: its earlier report (`2026-11-28-repo-neon.md`) and the final versions of the Lean files, README, `docs/problem.md`, `docs/progress.md` and `docs/research-note.md`. The report below is unedited. It was written in parallel with the Astra final check, before the changes listed in `2026-11-28-repo-final-astra.md`.

---

### 1. Status of issues from the earlier report

| Earlier issue | Status | One-line explanation |
|---|---|---|
| `Progress.lean`: `Localization` vacuous when `Minimizers g = ∅` | **fixed** | `(Minimizers g).Nonempty` is now conjoined, eliminating `Metric.infDist x ∅ = 0` vacuity, and the docstring and `docs/progress.md` §1 accurately explain closedness for the true `g`. |
| `docs/problem.md`: inaccurate table claim for `A ≤ 48` | **fixed** | `Checks.lean` now proves tight rational bounds fixing every displayed digit before `…` for `A = 20, 30, 48`, and `docs/problem.md` accurately distinguishes exact fractions, rational bounds, and rounded ratios. |
| `README.md`: false claim that each theorem states `native_decide` vs `decide +kernel` | **fixed** | `README.md` now points to the method table in `docs/progress.md#7-what-is-checked-in-lean`, which tags transitive callers (`winProb_eq_P_small`, `beatty_small`) as `native_decide` and explains the per-call axioms shown by `#print axioms`. |
| `docs/progress.md` §6 (now §7): inaccurate list of what is in `Progress.lean` | **fixed** | §7 now correctly places `RecursionMatchesGame` in `Problem.lean`, lists the four `Prop`s in `Progress.lean`, and notes that the cut inequalities, error rate, and §3 tools are not formalized yet. |
| `docs/progress.md` §1 table: `ShapeLimit` and `Reduction` rows | **fixed** | `ShapeLimit` is explicitly qualified as stating only the uniform limit, and `Reduction` states all three unproved hypotheses of `limit_of_uniqueness`. |
| `Progress.lean`: `CertifiedInterval` vacuous on `∅` | **partly fixed** | `CertifiedInterval` itself is unchanged (still vacuously true if `Minimizers g = ∅`), though `PaperFramework` now pairs it with nonempty `Localization` and `docs/progress.md` §1 explains why `M` is nonempty for the true shape function. |
| `Problem.lean`: `IsHardest` / `IsHardestGame` missing `1 ≤ B ≤ A` | **fixed** | Docstrings now explicitly state that `IsHardest` / `IsHardestGame` only compare values and that `1 ≤ B ≤ A` is imposed by `hardest` / `hardestGame`. |
| `README.md`: opening paragraph ("without replacement", "It is proved", "explicit") | **fixed** | Now specifies "uniformly at random without replacement", qualifies the paper proofs as AI-checked only, and uses "limiting function" (and `docs/progress.md` likewise drops "explicit"). |
| `docs/progress.md` §5 (now §6): unexplained "about 43%" next to `F'' ≈ 2.03` | **fixed** | Removed from `docs/progress.md` §6 (while `docs/research-note.md` §3 explains it in context as `2.03 / 4.69`). |
| `docs/progress.md` §§1–3: natural log, `t ∈ [0,1]`, undefined `𝓑` | **fixed** | Natural log is specified in §1, `max_{t ∈ [0,1]}` is written in §2, and `𝓑` and `λ` are identified in §3 with a pointer to the research note. |
| `Progress.lean`: unused `hC` in `mainQuestion_of_uniqueness`; `PaperFramework` and `limit_of_uniqueness` docstrings | **fixed** | `hC` was dropped from `mainQuestion_of_uniqueness`, `PaperFramework` says "proved on paper or certified by computation", and `limit_of_uniqueness` mentions the certified interval. |
| `docs/problem.md`: `P(3,2)` symmetry and recursion index ranges / split conditioning | **fixed** | Symmetry for placing `2` on the right, conditioning on the split count, and the ranges `0 ≤ j ≤ b − 1` and `b ≥ 1` (with `a, d ≥ 0` clear from the preceding text) are all included. |
| `README.md`: `[the author]` placeholder and leftover template setup section | **partly fixed** | The template setup section was removed, but the literal placeholder `[the author]` still remains in `README.md` (and also appears in `docs/research-note.md`). |
| `Checks.lean` header & `docs/progress.md` §6 (now §7) coverage discrepancies | **fixed** | `Checks.lean` header now covers sets and bounds for `A = 20, 30, 48` plus the Beatty check and transitive axiom dependence, and `docs/progress.md` §7 includes the bound theorems, `mainQuestion_of_uniqueness`, and `hardest_nonempty`. |
| *(Minor from §iv)* non-vacuity lemma for `hardest` and "strictly increasing" clarification | **fixed** | `hardest_nonempty` is proved in `Problem.lean`, and `docs/problem.md` clarifies that increasing means strictly increasing because drawn numbers are distinct. |

---

### 2. Review of new material

#### (a) `docs/progress.md` §5 ("Where the work is stuck")
Mostly clear, candid, and consistent with `docs/research-note.md` (note: I cannot verify the session count/date "eight research sessions / since session 5 (22 November 2026)" from the repository files alone, nor the external archive proofs/certificates). Four minor points of overstatement or imprecision:

- **Countermodels bullet (overstated / slightly imprecise):** It says *"Other models satisfy the cut inequalities and energy identities and still have a mode that wanders by order `√n`. So these ingredients alone, however precisely they are computed, cannot settle the question."*
  - A mode wandering by `Θ(√n)` does **not** prevent `B*(n)/n` from converging (since `Θ(√n)/n → 0`), nor does it by itself imply `|M| > 1`; it rules out proving bounded mode quasi-additivity (Open Problem 4 / the second sufficient condition in `docs/research-note.md` §3) from those ingredients alone.
  - Also, *"the mean-loss bound"* in the previous sentence is never introduced earlier in `docs/progress.md`; `docs/research-note.md` §6 specifies *"a mean loss ≥ 0.4037"*. Naming it explicitly (e.g., *"a mean-loss lower bound"*) would be clearer.
- **Curvature identity bullet (slightly understated):** Saying *"`R R'' = 2 R' 𝓑 − λ` would give strict convexity, since numerically `2R'𝓑 ≈ 0.519 > λ ≈ 0.310`. It is proved only under regularity assumptions..."* leaves slightly implicit that proving the inequality `2 R' 𝓑 > λ` on `I₀` is also open (not only the regularity assumptions for the identity), whereas `docs/research-note.md` §7 Open Problem 2 states both parts explicitly.
- **Truncations bullet (minor):** *"A uniform bound `R_N'' ≥ η > 0` for all large `N`"* omits *"on `I₀`"* (or *"on `I`"*), though clear in context. (Mathematically, uniform `R_N'' ≥ η > 0` on `I` plus `R_N → R` does imply `R(u) − (η/2)u²` is convex, hence `R` is strictly convex on `I ⊇ I₀`.)
- **Minor cross-section mismatch with §8 item 3:** §5 accurately notes that Open Problem 3 only rules out an interval of minimizers, not isolated ones, whereas §8 item 3 lists Open Problem 3 as an example of *"a genuinely new idea for uniqueness"* rather than partial progress toward uniqueness.

*(Side check on `docs/research-note.md`, seen for the first time: its internal algebra—including the mapping of `(0.690848, 0.691988)` inside `I₀ ⊂ I = [1139/512, 289/128]`, the `e^m` interval in §8, the `1/(t(1-t)) ≥ 4.682` lower bound, the `d_1 = 1` concave zero curve `U(r) = (r/2) log(2r − 1)`, and the scaling in Open Problem 3—checks out consistently. Minor carryover wording in the note itself: `[the author]`, "explicit" in the Abstract, and "Rows up to A = 48 are exact" next to rounded decimals in §1.)*

#### (b) Changed `Localization` (`Progress.lean`)
- **Correct.** Adding `(Minimizers g).Nonempty` removes empty-set vacuity cleanly, and both `limit_of_uniqueness` and `mainQuestion_of_uniqueness` project `hL.2` properly.
- The continuity/compactness explanation in `docs/progress.md` §1 (`g` concave on `[0,1]` with `0 ≤ g ≤ H`, hence continuous on `(0,1)` and squeezed to `0` at `0, 1`, so `g − H` attains its minimum on a nonempty closed set `M`) is mathematically sound.

#### (c) New lemma `hardest_nonempty` (`Problem.lean`)
- **Correct.** `Finset.exists_min_image` on `Finset.Icc 1 A` (inhabited by `1` via `hA : 1 ≤ A`) cleanly proves `(hardest A).Nonempty`, certifying in Lean that `MainQuestion` is non-vacuous. (The matching lemma for `hardestGame` is not included, which is fine since `mainQuestionGame_iff` relates the two under `RecursionMatchesGame`.)

#### (d) New and tightened bound theorems (`Checks.lean`)
- **Correct.** Checking the powers of `10` and decimal expansions:
  - `P_twenty_bounds`: `3136079 / 10^8 < P 20 14 < 3136080 / 10^8` fixes `0.03136079…` (consistent with `0.031361` in `docs/research-note.md`).
  - `P_thirty_bounds`: `334590 / 10^8 < P 30 21 < 334591 / 10^8` fixes `0.00334590…` (consistent with `0.0033459` in `docs/research-note.md`).
  - `P_fortyEight_bounds`: `523821 / 10^10 < P 48 33 < 523822 / 10^10` fixes `5.23821… · 10⁻⁵` (consistent with `5.2382×10⁻⁵` in `docs/research-note.md`).
- All three match their docstrings, `docs/problem.md`, and `docs/progress.md` §7.

#### (e) Rewritten split argument (`Recursion.lean`, `Game.lean`, `Problem.lean`, `docs/problem.md`)
- **Correct and much clearer.** Conditioning on the split counts (`j` smaller, `b − 1 − j` larger) gives the hypergeometric probability whose binomial factors are absorbed into `V(n, b) = C(n, b) P(n, b)`, and given the split the two sides are independent uniform copies of the game (with interleaving irrelevant because left and right boxes are disjoint and each arrival must go to its own side to win).
- The displayed recursion in `docs/problem.md` holds for all `b ≥ 1` (including `b > n`, where both sides are `0`), and matches `V` in `Recursion.lean`.
- One tiny phrasing note in `docs/problem.md`: *"For `A ≤ 48` Lean proves the sets `S_A`"* refers in context to the table rows up to `A = 48` (`Checks.lean` proves `A = 3, 5` and `10 ≤ A ≤ 48`, not `A = 1, 2, 4, 6, 7, 8, 9`); saying *"For the rows up to `A = 48`"* would be strictly literal.

---

### 3. Problem statement and clarity of status

- **Problem statement:** **Correct** in both `docs/problem.md` and `PlaceitLean/Problem.lean`. The game rules (`Game.winProb`), the exact recursion (`V`, `P`, `Vfast_eq`), the hardest-set definitions (`hardest`, `hardestGame`, `hardest_nonempty`), and the quantifier order in `MainQuestion` / `MainQuestionGame` (`∃ c, ∀ Bs, (∀ A, 1 ≤ A → Bs A ∈ hardest A) → Tendsto ...`) faithfully capture the mathematical problem and handle ties and `A = 0` properly.
- **Clarity of achievements and bottleneck:** **Clear.** The repository cleanly separates what Lean proves (reduction, table equivalence, game/recursion equivalence lemma, non-vacuity, finite checks), what is only stated as Lean `Prop`s, what is proved/certified on paper in the AI-checked archive, and what is open. Section 5 of `docs/progress.md` makes the exact bottleneck (`|M| = 1`) and the limitations of the current tools easy to see.

---

### 4. Final verdict

**Verdict: READY** to push to a private GitHub repository.

- **Blocking issues:** None. All substantive specification, verification-claim, and trust-model errors from the earlier review have been fixed, and the Lean formalization is clean and sound (relying on your stated build and `#print axioms` output, which I did not run myself).
- **Optional improvements:**
  1. **Tighten the countermodels bullet in `docs/progress.md` §5:** clarify that the `Θ(√n)` mode-deviation models rule out proving bounded mode quasi-additivity from the cut inequalities and energy identities (rather than directly refuting convergence of `B*(n)/n` or uniqueness), and specify *"a mean-loss lower bound"* instead of *"the mean-loss bound"*.
  2. **Replace `[the author]`** in `README.md` and `docs/research-note.md` (unless intentionally kept anonymous).
  3. **Minor wording precision in `docs/progress.md`:** in §5 note that proving `2R'𝓑 > λ` on `I₀` is open alongside the regularity assumptions, and add *"on `I₀`"* to the `R_N'' ≥ η > 0` sentence; in §8 item 3 describe Open Problem 3 as partial progress toward uniqueness (ruling out an interval of minimizers) rather than uniqueness itself.
  4. **Minor wording precision in `docs/problem.md`:** change *"For `A ≤ 48` Lean proves the sets `S_A`"* to *"For the rows up to `A = 48`, Lean proves the sets `S_A`"*.
  5. **Minor polish in `Progress.lean` / `docs/research-note.md`:** optionally add a one-line note on `CertifiedInterval` regarding nonemptiness (or conjoin `(Minimizers g).Nonempty`), and if editing `docs/research-note.md`, soften *"explicit"* in the Abstract and clarify that the decimal entries in its §1 table are rounded from exact rationals.


---

## Changes made after this report

- Optional items 1, 3 and 4 were already covered by the changes made after the Astra final check (Section 5 countermodel and curvature bullets, Section 8 item 3, `docs/problem.md` wording). In addition: "a lower bound `≥ 0.4037` on the mean loss"; "on `I₀`" in the truncation bullet.
- Item 5: the `CertifiedInterval` docstring now says that nonemptiness comes from `Localization`.
- Item 2: `[the author]` is a placeholder inserted into the review copy only; the real files name the author.
- Not changed yet: wording in `docs/research-note.md` (it mirrors revision 45 of the live document; to be fixed in its next revision).
- Later the same day: the two wording fixes in the research note (the split sentence in §1 and "explicit" in the abstract) were made in revision 47 of the live document and in `docs/research-note.md`.
