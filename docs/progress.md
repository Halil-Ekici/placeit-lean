# Progress so far (as of 10 December 2026)

**The main question is open.** What is proved: the question reduces to whether one variational problem has a unique minimizer, and any limit must lie in the certified interval `(0.690848, 0.691988)`. These results are in the research archive; they were developed through close human–AI collaboration and have not yet been vetted by an independent domain expert. Sections 1–8 describe the state on 28 November 2026; Section 9 summarizes the work since then. The Lean entries (the column "In Lean" in Section 1, Section 7, and item 2 of Section 8) were updated on 25 December 2026.

Status labels follow the research note:

- **PROVED**: a complete proof is in the research archive.
- **CERTIFICATE**: a finite computation with exact or outward-rounded arithmetic.
- **CONDITIONAL**: proved under stated hypotheses.
- **NUMERICAL**: floating-point evidence only.
- **HEURISTIC**: a non-rigorous argument (Section 9 only).
- **LEAN**: checked by the Lean kernel in this repository (finite computations marked `native_decide` also trust the compiled code).

The PROVED and CERTIFICATE results were developed through close human–AI collaboration, combining the author's direction, framing and iterative review with AI-assisted derivations (GPT-6.2 Astra, Claude Opus 5.5, Gemini). Cross-checks were run by AI models; no result has yet been vetted by an independent domain expert.

## 1. Framework

Notation: `H(t) = −t log t − (1−t) log(1−t)` is the binary entropy, with the natural logarithm (as everywhere below).

| Result | Statement | Status | In Lean |
|---|---|---|---|
| Cut inequalities | `max_j V(a,j)V(d,b−j) ≤ V(a+d,b) ≤ Σ_j V(a,j)V(d,b−j)` | PROVED | proved: `cut_lower`, `cut_upper` (termwise: `V_mul_le`) |
| Shape limit | `g(t) = lim (1/n) log V(n, ⌊nt⌋)` exists uniformly on `[0,1]`, `g` concave, `0 ≤ g ≤ H`, error `O(√(log n / n))` | PROVED | proved, except the error rate: `shapeLimit_shape` (the uniform limit, statement `ShapeLimit`), `ShapeLimit.concaveOn`, `ShapeLimit.nonneg`, `ShapeLimit.le_binEntropy`. The error rate has no Lean statement |
| Localization | `dist(B*(n)/n, M) → 0` for every choice, `M = argmin_{[0,1]} (g − H)`; since `M` is nonempty and closed, this means every limit point lies in `M` | PROVED | proved for every shape limit: `localization_of_shapeLimit` (statement `Localization`: distance form, with `M` nonempty) |
| Certified interval | `M ⊆ (0.690848, 0.691988)` | CERTIFICATE | stated, not proved: `CertifiedInterval` |
| Reduction | localization + certified interval + uniqueness (`M = {c}`) ⇒ `B*(A)/A → c` for every choice, and `c` is in the interval. Of the three hypotheses, localization is now proved in Lean; the certified interval and uniqueness are not | LEAN | proved: `limit_of_uniqueness`. Without the interval, uniqueness is the only hypothesis left: `mainQuestion_of_uniqueness_shape` |

Note on `Localization`: in Mathlib the distance to the empty set is `0`, so the Lean statement includes `M` nonempty; otherwise it would hold trivially for an empty `M`. For the true shape function `M` is nonempty and closed: `g` is continuous on `[0,1]` (Lean: `ShapeLimit.continuousOn`), so `g − H` attains its minimum on a nonempty closed set. Nonemptiness is a Lean theorem (`minimizers_nonempty`); closedness is a paper argument with no Lean statement. Also `Uniqueness` makes `M` a single point, so the proved reduction is not affected.

So the open core is:

> **Uniqueness.** Is `M = argmin (g − H)` a single point? (Lean: `Uniqueness`.)

Given localization, uniqueness is sufficient for the main question (Lean: `mainQuestion_of_uniqueness_shape`). It is not known to be necessary.

## 2. Reformulations of uniqueness

Let `Ψ(h) = max_{t ∈ [0,1]} [g(t) + h t]` (the pressure) and `R(u) = exp Ψ(log u)`, with `m = min_{t ∈ [0,1]} (g(t) − H(t))`.

- **Support line (PROVED).** `R(u) ≥ e^m (1 + u)` for all `u > 0`, with equality exactly when `u/(1+u) ∈ M`.
- `Ψ` is convex in `h`, but **convexity of `R` in `u` is not proved.** So `M` could in principle be several separate points.
- **Sufficient condition.** If `R` is strictly convex on `I₀ = [2.23465, 2.24663]`, then `M` is a single point.

## 3. Tools built so far

- **Riccati formulation (PROVED).** The generating series `G(x,u) = Σ M_n(u) xⁿ`, with `M_n(u) = max_b V(n,b) u^b`, satisfies `G_u = x G² − x D`, where `D` collects nonnegative "Bellman losses" `d_n`.
- **Computable truncations (PROVED).** Keeping the first `N` exact rows gives functions `R_N` with `R ≤ R_N` and `0 ≤ log R_N − log R ≤ 64/N` for `N ≥ 64`.
- **Curvature certificates (CERTIFICATE).** `R_32` and `R_64` are strictly convex on an interval containing `I₀`. This does not pass to `N = ∞` on its own.
- **Boundary identity (PROVED, no extra hypotheses).** An exact integral identity links the regular part of `G` near its singularity to a weighted average of the losses.
- **Curvature identity (CONDITIONAL).** Under regularity assumptions, `R R'' = 2 R' 𝓑 − λ`, where `𝓑` is the boundary term from the identity above and `λ` is the mean normalized loss (both defined in the research note). Numerically `2R'𝓑 ≈ 0.519 > λ ≈ 0.310`, which would mean strict convexity.

## 4. What does not work

Countermodels show that the following cannot prove uniqueness on their own:

- bottom-up induction on sup-norm errors (errors inflate by a constant factor per scale);
- the cut inequalities, amplitude bounds and energy identities alone;
- nonnegativity of the losses alone;
- the first 48 exact rows plus scalar data (a model keeps them and still has an affine branch `R(u) = e^m(1+u)`);
- positivity of the losses after the first positive one (`d₁₂ = 0` on all of `I₀`);
- global log-convexity of `P(n, ·)` (fails at `n = 6`: `P(6,2)² > P(6,1)·P(6,3)`, checked in Lean).

These suggest that a proof must use the exact sum over splits in large rows.

## 5. Where the work is stuck

There have been eight research sessions. The framework of Section 1 was in place after the first sessions. Since session 5 (22 November 2026), four sessions have ended at the same missing step: **proving that `M` is a single point.**

Concretely, the missing step is to rule out that `R` touches its support line `e^m (1 + u)` at two or more points of `I₀` (Section 2). Each available tool stops short of this:

- **Truncations.** `R_32` and `R_64` are certified strictly convex near `I₀`, and `R_N → R`. But the bound `0 ≤ log R_N − log R ≤ 64/N` controls values, not second derivatives, so strict convexity does not pass to `N = ∞`. A uniform bound `R_N'' ≥ η > 0` on `I₀` for all large `N` would close the gap (Open Problem 2 of the note).
- **Curvature identity.** `R R'' = 2 R' 𝓑 − λ` is proved only under regularity assumptions on `R` and on the losses that are themselves open. Two steps remain: justify the identity on `I₀`, and prove `2R'𝓑 > λ` throughout `I₀`. The values `2R'𝓑 ≈ 0.519` and `λ ≈ 0.310` are numerical estimates at `u = 2.24`.
- **Boundary identity.** It holds without extra assumptions and could exclude an affine piece of `R` (Open Problem 3 of the note), but that would rule out an interval of minimizers, not several isolated ones.
- **Countermodels** (Section 4). One model keeps the first 48 exact rows, the amplitude bounds, supermultiplicativity and a lower bound `≥ 0.4037` on the mean loss, and still has an affine piece of `R`, so its `M` contains a nondegenerate interval. So these ingredients alone, however precisely they are computed, cannot prove uniqueness. (Other models, which satisfy the cut inequalities and energy identities, block a different route: they have mode deviation of order `√n`, which rules out bounded mode deviation but not convergence of the ratio.)

The recent sessions produced reformulations of this step, not new leverage on it. Our estimate (not a proved fact) is that more sessions of the same kind are unlikely to help. What is needed is a human expert reading, or a genuinely different method that uses the exact split structure of large rows (Section 8).

## 6. Numerical picture (NUMERICAL)

| Quantity | Value | Data |
|---|---|---|
| conjectured limit `c` | 0.69141956 | `n ≤ 9500` |
| Beatty form `B*(n) = ⌊cn + d⌋` with `c ∈ [0.69141915, 0.69141965]`, `d ≈ 0.6331` (for example `c = 0.6914194`) | holds | `10 ≤ n ≤ 6000` (checked in Lean for `10 ≤ n ≤ 48`) |
| curvature at the minimizer | `F'' ≈ 2.03 > 0` | `n ≤ 6000` |

## 7. What is checked in Lean

| Lean theorem | What it says | Method |
|---|---|---|
| `Vfast_eq` | the fast table equals the recursion `V` for all `n, b` | proof |
| `mainQuestionGame_iff` | if the recursion matches the game, the two main questions agree | proof |
| `limit_of_uniqueness` | localization + certified interval + uniqueness ⇒ the limit exists and lies in the interval | proof |
| `mainQuestion_of_uniqueness` | localization + uniqueness ⇒ the main question | proof |
| `hardest_nonempty` | `S_A` is nonempty for `A ≥ 1`, so the main question is not vacuous | proof |
| `Game.winProb_eq_P`, `recursionMatchesGame` | the game defined from its rules equals `P` for all `A`, `B` | proof |
| `mainQuestionGame_iff_mainQuestion`, `hardestGame_eq_hardest` | the two main questions agree, with no hypothesis; the game and the recursion have the same hardest box counts | proof |
| `V_rec`, `V_self`, `V_one`, `V_pos` | the recursion as one equation for all `n, b`; `V(n,n) = 1`; `V(n,1) = n`; `V(n,b) > 0` for `b ≤ n` | proof |
| `cut_lower`, `cut_upper`, `V_mul_le` | the two cut inequalities of Section 1; termwise `V(a,i)·V(d,j) ≤ V(a+d,i+j)` | proof |
| `V_le_choose`, `P_le_one`, `P_pos` | `V(n,b) ≤ C(n,b)`; `P ≤ 1`; `P(n,b) > 0` for `b ≤ n` | proof |
| `Mrow_mul_le`, `Zrow_le_mul` | for real `u ≥ 0`: `M_a(u)·M_d(u) ≤ M_{a+d}(u)` and `Z_{a+d}(u) ≤ Z_a(u)·Z_d(u)`, where `M_n(u) = max_b V(n,b)u^b` and `Z_n(u) = Σ_b V(n,b)u^b` | proof |
| `shapeLimit_shape`, `exists_shapeLimit` | `(1/n) log V(n, ⌊nt⌋)` converges uniformly on `[0,1]`; the limit is the function `shape` | proof |
| `ShapeLimit.continuousOn`, `ShapeLimit.concaveOn`, `ShapeLimit.nonneg`, `ShapeLimit.le_binEntropy`, `ShapeLimit.eqOn_shape` | every shape limit `g` is continuous and concave on `[0,1]`, has `0 ≤ g ≤ H` there, and equals `shape` there | proof |
| `logP_sub_F_tendsto` | for every shape limit `g`: `(1/n) log P(n,k) − (g − H)(k/n) → 0`, uniformly in `0 ≤ k ≤ n` | proof |
| `localization_of_shapeLimit`, `localization_shape` | localization for every shape limit, in particular for `shape` | proof |
| `paperFramework_iff_certifiedInterval` | `PaperFramework` holds exactly if the certified interval holds for `shape` | proof |
| `mainQuestion_of_uniqueness_shape`, `mainQuestionGame_of_uniqueness_shape` | uniqueness for `shape` ⇒ the main question, for the recursion and for the game | proof |
| `winProb_eq_P_small` | the game defined from its rules equals `P` for `A ≤ 6` | `native_decide` |
| `V_two_one`, `V_three_two`, `V_seven_six`, `P_six` | small values from the note | kernel `decide` |
| `P_six_not_logConvex` | `P(6,1)·P(6,3) < P(6,2)²` | kernel `decide` |
| `hardest_three`, `hardest_five`, `hardest_ten` | `S_3 = {2}`, `S_5 = {4}`, `S_10 = {7}` and their values | kernel `decide` |
| `hardest_twenty`, `hardest_thirty`, `hardest_fortyEight` | `S_20 = {14}`, `S_30 = {21}`, `S_48 = {33}` | `native_decide` |
| `P_twenty_bounds`, `P_thirty_bounds`, `P_fortyEight_bounds` | rational bounds on `P(20,14)`, `P(30,21)`, `P(48,33)` | `native_decide` |
| `beatty_small` | `S_n = {⌊cn + d⌋}` for `10 ≤ n ≤ 48`, with the exact rationals `c = 0.69141956`, `d = 0.6331` | `native_decide` |

Each use of `native_decide` adds an axiom that asserts the result of the compiled computation (in this Lean version it is named like `beatty_small_fast._native.native_decide.ax_1_1`). Theorems built from them depend on it too (for example `beatty_small`, `winProb_eq_P_small`). `#print axioms` shows this: the proved theorems such as `limit_of_uniqueness`, `hardest_nonempty` and `hardest_ten` use only `propext`, `Classical.choice` and `Quot.sound`. So does every theorem in the ten files added on 25 December 2026.

Not proved in Lean: the certified interval (stated as `CertifiedInterval` in `Progress.lean`; a computer certificate outside Lean), uniqueness (`Uniqueness` there; the open problem) and the main question itself (`MainQuestion`, `MainQuestionGame`; open). The error rate of the shape limit, the pressure and amplitude results of the note and the tools of Section 3 have no Lean statement.

## 8. Next steps

1. Get the research note read by a human expert.
2. In Lean: `RecursionMatchesGame` (the recursion is correct for the game) and the cut inequalities are now proved (Section 7). Still outside Lean are the certified interval and the error rate of the shape limit; formalizing them is possible later work, not a plan.
3. In the research: a genuinely new idea for uniqueness, for example showing directly that the true split structure rules out an affine branch of `R` (Open Problem 3 of the note). That alone would exclude an interval of minimizers, not several isolated ones.

## 9. Work since 28 November (as of 10 December 2026)

Six more research rounds (4–10 December, with Claude models; cross-checked by AI referee passes with independent code, not yet vetted by an independent domain expert) studied the rows at the scale of single entries and, in the last round, inequalities between games of different sizes. **None of them proves uniqueness.** Details and status labels are in Sections 9 and 10 of the [research note](research-note.md). Nothing in this section is formalized in Lean.

Fine structure of the rows (note §9):

- **Almost-everywhere criterion (PROVED).** Uniqueness follows if `liminf Var_n(h)/n > σ(h)(1 − σ(h))` for almost every tilt `h` near `logit M`, where `Var_n` is the variance of the tilted row. Single resonant tilts play no role.
- **Exact one-step structure (PROVED).** Max-convolution merges the sorted level lists of the two child rows; each level of the parent is a weighted average of one selected child level per split. At a fixed tilt the step is a contraction with constant exactly 1, so no induction over `n` at a fixed tilt gains anything by itself.
- **Beatty form (NUMERICAL, `n ≤ 40000`).** Away from resonances the tilted mode is `⌊(n+1)Ψ'(h) − θ(h)⌋` with `θ = 1/2 − Ψ''/Ψ'`. Two consequences fit the data to `10⁻³` or better: an amplitude law `M_n ≈ R'·Rⁿ` and a formula for the mean Bellman loss.
- **Rational resonances (NUMERICAL, with a PROVED one-step source).** At densities `p/q` the second derivative of `g` appears to have a jump or cusp of size about `1/q²`. In long multiscale runs (`n` up to `10¹⁸`) the drift stops at every rational examined.

Consecutive rows (note §10):

- **Probability monotonicity (PROVED, coupling).** `P(n+1,b) ≤ P(n,b)` and `P(n+1,b+1) ≤ P(n,b)`.
- **Interlacing (conjecture).** `α_{n+1}(b+1) ≤ α_n(b) ≤ α_{n+1}(b)` for the levels `α_n(b) = log V(n,b+1) − log V(n,b)`. No violation in exact arithmetic for `n ≤ 370` or in floating point for `n ≤ 2001`. It would give log-concavity of every row. A one-step induction on the natural class of families is false (exact counterexample).
- **Entropy normalisation (conjecture).** With `C°(n,b) = nⁿ/(b^b (n−b)^{n−b})`, the ratio `V(n,b)/C°(n,b)` is log-convex in `b` on every row tested (exact for `n ≤ 370`). If this holds for all large `n`, then `g − H` is convex (PROVED implication) and uniqueness reduces to excluding a flat piece (Open Problem 3 of the note). It is not preserved by one step of the recursion.
- **Additivity of the tilted modes across a cut (conjecture).** Let `N_n(x)` be the number of levels of row `n` that are at least `x` (the tilted mode). Then `|N_{a+d}(x) − N_a(x) − N_d(x)| ≤ 1` for all `a`, `d` and `x`. No violation in exact arithmetic for `a + d ≤ 400` or in floating point for `a + d ≤ 2001`. It implies bounded mode deviation with constant 1 and that `Ψ` is `C¹` (PROVED implications). Together with strict log-concavity of the rows and the entropy inequality near the critical density, it would give `lim B*(A)/A = max M` through the conditional result on mode quasi-additivity (note §3 and §10.6). It is not preserved by one step of the recursion (exact counterexample).
- **Minimum of a row (NUMERICAL).** `min_B P(n,B) ≈ √(2πc(1−c)n)·e^{m(n+1)}` with `e^m ≈ 0.78361`; the ratio is `1.0001` at `n = 2000`.
- **Submultiplicativity of the winning probability (conjecture, added 10 December).** `P(a+d, i+j) ≤ P(a,i)·P(d,j)`: one game is at least as hard as two independent games played side by side. No violation in exact arithmetic for `a + d ≤ 400` or in floating point on samples up to `a + d = 2001`; the case `d = 1` is the probability monotonicity above. If it holds, even up to a factor `e^{o(a+d)}`, then `g − H` is convex (PROVED implication) and uniqueness reduces to excluding a flat piece (Open Problem 3 of the note). Unlike the three conjectures above it compares games of different sizes directly, and its margin grows with the size. A one-step form, an inequality for the first arrival, implies it (PROVED implication) and holds in exact arithmetic for `a + d ≤ 22`. A stronger form in which the player sees which numbers belong to which game holds for `a + d ≤ 8` but is expected to fail for large sizes, so a proof has to use that the player does not see this (note §10.7).

Where this leaves the question: every route to uniqueness still needs control of the rows at relative order `1/n` at all scales (the phase structure near rational densities). The submultiplicativity conjecture would give convexity of `g − H` without it, but not strict convexity. The note lists the missing statements (§9.6, §10.8) and Open Problems 6–12.
