# Progress so far (as of 28 November 2026)

**The main question is open.** What is proved: the question reduces to whether one variational problem has a unique minimizer, and any limit must lie in the certified interval `(0.690848, 0.691988)`. These results are in the research archive and have been checked by AI models only.

Status labels follow the research note:

- **PROVED**: a complete proof is in the research archive.
- **CERTIFICATE**: a finite computation with exact or outward-rounded arithmetic.
- **CONDITIONAL**: proved under stated hypotheses.
- **NUMERICAL**: floating-point evidence only.
- **LEAN**: checked by the Lean kernel in this repository (finite computations marked `native_decide` also trust the compiled code).

The PROVED and CERTIFICATE results come from research sessions with AI models (GPT-6.2 Astra, Claude Opus 5.5, Gemini). They were cross-checked by AI models, not yet by a human expert.

## 1. Framework

Notation: `H(t) = −t log t − (1−t) log(1−t)` is the binary entropy, with the natural logarithm (as everywhere below).

| Result | Statement | Status | In Lean |
|---|---|---|---|
| Cut inequalities | `max_j V(a,j)V(d,b−j) ≤ V(a+d,b) ≤ Σ_j V(a,j)V(d,b−j)` | PROVED | not formalized |
| Shape limit | `g(t) = lim (1/n) log V(n, ⌊nt⌋)` exists uniformly on `[0,1]`, `g` concave, `0 ≤ g ≤ H`, error `O(√(log n / n))` | PROVED | only the uniform limit is stated: `ShapeLimit` |
| Localization | `dist(B*(n)/n, M) → 0` for every choice, `M = argmin_{[0,1]} (g − H)`; since `M` is nonempty and closed, this means every limit point lies in `M` | PROVED | stated (distance form, with `M` nonempty): `Localization` |
| Certified interval | `M ⊆ (0.690848, 0.691988)` | CERTIFICATE | stated: `CertifiedInterval` |
| Reduction | localization + certified interval + uniqueness (`M = {c}`) ⇒ `B*(A)/A → c` for every choice, and `c` is in the interval; the three hypotheses are not proved in Lean | LEAN | proved: `limit_of_uniqueness` |

Note on `Localization`: in Mathlib the distance to the empty set is `0`, so the Lean statement includes `M` nonempty; otherwise it would hold trivially for an empty `M`. For the true shape function `M` is nonempty and closed: by the shape-limit results `g` is concave with `0 ≤ g ≤ H`, hence continuous on `[0,1]` (at the endpoints because `H(0) = H(1) = 0`), so `g − H` attains its minimum on a nonempty closed set. Also `Uniqueness` makes `M` a single point, so the proved reduction is not affected.

So the open core is:

> **Uniqueness.** Is `M = argmin (g − H)` a single point? (Lean: `Uniqueness`.)

Given localization, uniqueness is sufficient for the main question. It is not known to be necessary.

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
| Beatty form `B*(n) = ⌊cn + d⌋`, `d ≈ 0.6331` | holds | `10 ≤ n ≤ 6000` (checked in Lean for `10 ≤ n ≤ 48`) |
| curvature at the minimizer | `F'' ≈ 2.03 > 0` | `n ≤ 6000` |

## 7. What is checked in Lean

| Lean theorem | What it says | Method |
|---|---|---|
| `Vfast_eq` | the fast table equals the recursion `V` for all `n, b` | proof |
| `mainQuestionGame_iff` | if the recursion matches the game, the two main questions agree | proof |
| `limit_of_uniqueness` | localization + certified interval + uniqueness ⇒ the limit exists and lies in the interval | proof |
| `mainQuestion_of_uniqueness` | localization + uniqueness ⇒ the main question | proof |
| `hardest_nonempty` | `S_A` is nonempty for `A ≥ 1`, so the main question is not vacuous | proof |
| `winProb_eq_P_small` | the game defined from its rules equals `P` for `A ≤ 6` | `native_decide` |
| `V_two_one`, `V_three_two`, `V_seven_six`, `P_six` | small values from the note | kernel `decide` |
| `P_six_not_logConvex` | `P(6,1)·P(6,3) < P(6,2)²` | kernel `decide` |
| `hardest_three`, `hardest_five`, `hardest_ten` | `S_3 = {2}`, `S_5 = {4}`, `S_10 = {7}` and their values | kernel `decide` |
| `hardest_twenty`, `hardest_thirty`, `hardest_fortyEight` | `S_20 = {14}`, `S_30 = {21}`, `S_48 = {33}` | `native_decide` |
| `P_twenty_bounds`, `P_thirty_bounds`, `P_fortyEight_bounds` | rational bounds on `P(20,14)`, `P(30,21)`, `P(48,33)` | `native_decide` |
| `beatty_small` | `S_n = {⌊cn + d⌋}` for `10 ≤ n ≤ 48`, with the exact rationals `c = 0.69141956`, `d = 0.6331` | `native_decide` |

Each use of `native_decide` adds an axiom that asserts the result of the compiled computation (in this Lean version it is named like `beatty_small_fast._native.native_decide.ax_1_1`). Theorems built from them depend on it too (for example `beatty_small`, `winProb_eq_P_small`). `#print axioms` shows this: the proved theorems such as `limit_of_uniqueness`, `hardest_nonempty` and `hardest_ten` use only `propext`, `Classical.choice` and `Quot.sound`.

Not proved in Lean: that the recursion matches the game for all `A` (stated as `RecursionMatchesGame` in `Problem.lean`), the shape limit, localization and the certified interval (stated as `ShapeLimit`, `Localization`, `CertifiedInterval` in `Progress.lean`; `Uniqueness` there is the open problem). The cut inequalities, the error rate and the tools of Section 3 have no Lean statement yet.

## 8. Next steps

1. Get the research note read by a human expert.
2. In Lean: prove `RecursionMatchesGame` (the recursion is correct for the game) and the cut inequalities.
3. In the research: a genuinely new idea for uniqueness, for example showing directly that the true split structure rules out an affine branch of `R` (Open Problem 3 of the note). That alone would exclude an interval of minimizers, not several isolated ones.
