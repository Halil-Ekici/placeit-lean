# The hardest box ratio in PlaceIt — reductions and an open question

Halil İbrahim Ekici · draft research note, 28 November 2026. Every claim carries a status label.

Based on revision 47 of the working document, with a link to the Lean repository added in §8. Section 9 and Problems 6–8 were added on 5 December 2026.

## Abstract

The main question is still open: does B*(A)/A converge, where B*(A) is a box count that makes PlaceIt hardest? Numerically the limit appears to be c ≈ 0.69141956.

What we can prove:
- Every accumulation point of B*(A)/A lies in the certified interval (0.690848, 0.691988).
- The limit exists if a one-dimensional variational problem, defined by the limit shape g (which has no known closed form), has a unique minimizer. Strict convexity of a related function R on a short interval would be enough.
- The pressure has a Riccati formulation with computable truncations. For two truncations we certify strict convexity on the relevant interval.
- An exact boundary identity holds with no extra hypotheses.

We also record countermodels that rule out several natural proof strategies, and precise open problems. Section 9 describes the fine structure of the rows (Beatty form, rational resonances and their saturation), mostly numerically; it does not settle the question.

Status labels. PROVED means a complete proof exists in the project archive. CONDITIONAL means proved under stated hypotheses. CERTIFICATE means a finite computation with outward-rounded or exact arithmetic. NUMERICAL means floating-point evidence only. HEURISTIC, used in §9 only, marks a non-rigorous argument.

## 1. The game and the exact recursion

B distinct numbers are drawn uniformly without replacement from {1, …, A}, where 1 ≤ B ≤ A. They arrive one at a time. Each number must be placed immediately and irrevocably into one of B empty boxes in a row. The player wins if the boxes end up in increasing order. P(A,B) is the optimal winning probability, and the hardest box counts are S_A = argmin_B P(A,B). This is the game studied by Ruiz Cuevas, Chock and Subercaseaux [1].

Question. Does B*(A)/A converge for every choice B*(A) ∈ S_A?

Write V(n,b) = C(n,b)·P(n,b), with V(n,0) = V(n,n) = 1 and V(n,b) = 0 for b < 0 or b > n. The first arrival splits the remaining n−1 values into a smaller part of size a and a larger part of size d. If the first arrival goes into box j+1, a win needs exactly j of the later arrivals to be smaller and b−1−j to be larger; the probability of that split gives the binomial factors absorbed into V. Given the split, the arrival orders on the two sides are independent and uniform, so each side is a smaller copy of the game. This gives the exact recursion (PROVED):

    b V(n,b) = sum_{a+d=n-1} max_j V(a,j) V(d,b-1-j),   1 ≤ b ≤ n.

W(n,b) = b!·V(n,b) is an integer, so small rows can be computed exactly. Checks: V(2,1) = 2, V(3,2) = 5/2, V(7,6) = 11/3.

| A | S_A | min_B P(A,B) | B*/A |
|---|---|---|---|
| 3 | {2} | 5/6 | 0.667 |
| 5 | {4} | 13/20 | 0.800 |
| 10 | {7} | 0.25998 | 0.700 |
| 20 | {14} | 0.031361 | 0.700 |
| 30 | {21} | 0.0033459 | 0.700 |
| 48 | {33} | 5.2382×10⁻⁵ | 0.6875 |
| 6000 | {4149} | — | 0.69150 |
| 9500 | {6569} | — | 0.69147 |

Rows up to A = 48 are exact (CERTIFICATE, exact rational arithmetic). The rows for A = 6000 and 9500 are CERTIFICATE, taken from the archive's certified tables.

## 2. Asymptotic framework

The hardest ratios are localized by a large-deviation shape function. Notation: H is the binary entropy, M_n(u) = max_b V(n,b)u^b and Z_n(u) = Σ_b V(n,b)u^b. The cut inequalities below are PROVED:

    max_j V(a,j)V(d,b-j) ≤ V(a+d,b) ≤ sum_j V(a,j)V(d,b-j).

They make M_n supermultiplicative and Z_n submultiplicative.

1. Shape limit (PROVED). g(t) = lim (1/n) log V(n, ⌊nt⌋) exists uniformly, with error O(√(log n / n)). g is concave and 0 ≤ g ≤ H.
2. Pressure (PROVED). For h real, Ψ(h) = sup_N (1/N) log M_N(e^h) = inf_N (1/N) log Z_N(e^h) = max_t [g(t) + ht].
3. Amplitude (PROVED). There is a universal C < ∞ with e^{−C} ≤ M_n(u)·e^{−nΨ(log u)} ≤ 1 for all n ≥ 0 and u > 0.
4. Localization (PROVED). Put F = g − H, m = min F and M = argmin F. Then (1/n) log P(n,k) → F(k/n) uniformly, and dist(B*(n)/n, M) → 0 for every choice of minimizers. Moreover M = σ(argmin J) with J(h) = Ψ(h) − log(1+e^h), and g is differentiable at every point of M.
5. Certified interval (CERTIFICATE). M ⊂ (0.690848, 0.691988) and −0.24384547 < m < −0.24384431. The previous interval was (0.690644, 0.692207).

The interval improvement in item 5 rests on a geometric-mean recursion (PROVED). Fix 0 < t < 1 and put U(m,k) = V(m−1, k−1). Let A_m be the geometric mean of U(m, ⌊tm⌋) and U(m, ⌊tm⌋+1), with weights 1 − {tm} and {tm}. Then

    (tm − 1) A_m ≥ sum_{i=1}^{m-1} A_i A_{m-i}   (m ≥ 1).

The proof couples the rounding of all children through one uniform shift X, so that the child degrees add up exactly. Feeding certified lower bounds for the first 5001 rows into this recursion gives g(0.6905) ≥ 0.37485599068 and g(0.6925) ≥ 0.37324203707. These two values cut off both ends of the old interval.

## 3. Reduction to uniqueness

It suffices to show that M is a single point. If it is, item 4 of §2 gives lim B*(A)/A = that point for every choice of minimizers (PROVED).

Support-line form (PROVED). Let R(u) = exp Ψ(log u). Then for every u > 0

    R(u) ≥ e^m (1+u),   R(u) = e^m (1+u)  ⇔  u/(1+u) ∈ M.

Ψ is convex in h = log u, but convexity of R in u is not proved. If R is strictly convex on I_0 = [2.23465, 2.24663], the line touches R at most once and M is a single point. M contains a nondegenerate interval exactly when R = e^m(1+u) on a subinterval of I_0; then P(n, ⌊tn⌋) is exponentially flat there and g = H + m. Ruling out such an affine branch does not by itself exclude several isolated minimizers.

Probabilistic form (PROVED). J(h) = lim (1/n) log E[P(n, Bin(n, σ(h)))], where σ is the logistic function. Uniqueness says J has a single global minimizer; this rules out both a flat stretch at the minimum and several separate minima.

Known sufficient conditions (CONDITIONAL). Each of these implies the main result:
- A one-sided curvature bound g(t+s) + g(t−s) − 2g(t) ≥ −Ks² for all t, s with t ± s in one interval L ⊇ M, with K < 1/(t(1−t)) (at least 4.682 on M). This makes F strictly convex on L.
- Mode quasi-additivity |β_n − 1 − β_a − β_d| ≤ D, where β_n(u) is any degree maximizing V(n,b)u^b and h = log u ranges over a fixed interval around logit M, together with asymptotic local log-concavity of the rows and strict convexity of Ψ. Under these, lim B*(A)/A = max M even without uniqueness.
- Uniform strict convexity of the computable truncations R_N of §4.

Why it is hard. At exponential scale the recursion is degenerate: every concave g satisfies it. All information sits in subexponential factors and in the exact sum over splits. Numerically −g''(t*) ≈ 2.66 while 1/(t*(1−t*)) ≈ 4.69. So F'' ≈ 2.03 > 0, a margin of about 43% (NUMERICAL, n ≤ 6000).

## 4. Riccati formulation and computable truncations

The pressure is the first singularity of a Riccati equation driven by nonnegative Bellman losses.

Loss (PROVED). Define d_n(u) = sum_{a+d=n-1} M_a(u)M_d(u) − M_n'(u) ≥ 0 for a.e. u > 0.

At the active degree b, M_n' equals the Bellman sum, in which all splits must share the degree b−1. Dropping that constraint gives M_aM_d, so d_n ≥ 0. With G(x,u) = Σ M_n(u)x^n and D(x,u) = Σ d_n(u)x^{n−1}, the recursion becomes

    G_u = x G² − x D,   G(x,0) = 1/(1−x).

Without losses the solution is 1/(1 − x(1+u)) and R would equal 1 + u.

Truncations (PROVED). Keep the true rows for n ≤ N and set Y_n' = Σ Y_aY_d, Y_n(0) = 1 for n > N. Let R_N = limsup Y_n^{1/n}. Then for all u ≥ 0

    R ≤ R_{N+1} ≤ R_N ≤ 1+u,   0 ≤ log R_N − log R ≤ 64/N  (N ≥ 64).

The proof is a differential comparison. It uses the slope bound R'_− > 1/10 (one-sided derivative), which follows from 1 + u/e ≤ R(u) ≤ 1 + u and the convexity of Ψ.

Zero curve (PROVED). Put K_N(r,v) = Σ_{n≤N} d_n(v) r^{−n−1} and solve f_vv = K_N f with f(r,0) = r − 1 and f_v(r,0) = −1. Then for U > 0, R_N(U) is the unique root r > 1 of f(r,U) = 0, and R_N is C². So R_N is computable from finitely many exact rows.

Curvature certificates (CERTIFICATE). Let I = [1139/512, 289/128], which contains I_0. Validated ODE integration with outward rounding gives, on all of I:

| Truncation | R_N'' on I | Unique minimizer of R_N/(1+u) in I |
|---|---|---|
| N = 32 | [0.0421, 0.1173] | yes |
| N = 64 | [0.0550, 0.1085] | yes |

The gap is passing to N = ∞. Uniform convergence of R_N does not carry strict convexity to the limit. The bound is stated for N ≥ 64; at N = 64 it equals 1, so it gives no quantitative information at the certified sizes and only proves R_N → R.

## 5. Boundary identity and curvature identity

Curvature of R is tied to two global averages: the regular part of G at its pole and the mean Bellman loss.

Normalized recursion (PROVED). For any C¹ function ρ > 0, put c_n = M_nρ^{−n} and δ_n = d_nρ^{1−n}. Then for a.e. u

    ρ c_n' = sum_{a+d=n-1} c_a c_d − n ρ' c_n − δ_n.

Boundary identity (PROVED, no extra hypotheses). Fix U > 0 and r = R(U). For 0 < y < U put J_r(y) = G(1/r, U−y) − r/y. Then J_r ≥ 0 and, for every 0 < s < U,

    r J_r(s) = (1/s²) ∫_0^s y² [ D(1/r, U−y) − J_r(y)² ] dy.

Both integrals are finite. The proof integrates the Riccati equation for r/G up to the singular point, where r/G → 0 by the amplitude bound. Write W_r(s) for the first integral term and assume R(U) − R(U−y) ≥ κy. Then κ²W_r(s) ≤ rJ_r(s) ≤ W_r(s). So a bounded weighted loss average is equivalent to a bounded regular part.

Curvature identity (CONDITIONAL). Assume R is C² near u and the Abel means of δ_n = d_nR^{1−n} have a joint limit λ(u). Then

    R R'' = 2 R' 𝓑 − λ,   𝓑 = lim_{z↑1} [ G(z/R, u) − R'/(1−z) ].

The leading pole coefficient equals R' under a weaker local bound on the loss averages.

Truncated version (PROVED). For each fixed N the dominant singularity of the truncated series is a single simple pole, and

    sum_{n≥0} ( Y_n(U) R_N(U)^{−n} − R_N'(U) ) = R_N(U) R_N''(U) / (2 R_N'(U)),

with geometric convergence. Finitely many losses produce no simple-pole term. The certified positivity in §4 is therefore positivity of a regular part.

Numbers (NUMERICAL, n ≤ 3000, u = 2.24). R'' ≈ 0.0826, R' ≈ 0.78356, 𝓑 ≈ 0.331 and λ ≈ 0.3096. The two sides of the identity agree to 2–3 digits across u ∈ [2.228, 2.252]. Strict convexity amounts to 2R'𝓑 ≈ 0.519 > λ ≈ 0.310.

## 6. Obstructions

The countermodels below show that the listed inequalities and averages alone do not suffice. They suggest that a proof must use the exact sum over splits in large rows.

| Approach | Why it fails | Status |
|---|---|---|
| Bottom-up sup-norm induction | The larger child κ = max(x−1, n−x) gives (1/n)Σκ^{−p} = Φ(p)n^{−p}(1+o(1)) with Φ(p) = 2(1−2^{p−1})/(1−p) > 1 for p > 0 (Φ(1) = 2 log 2). So a bound of the form Cn^{−p} inflates by a constant factor per scale. | PROVED |
| Cut inequalities, amplitude bounds, convexity, energy integrals | Explicit models satisfy all of them, including an L² energy identity and local flatness at the mode, yet have Θ(√n) mode deviation. | PROVED |
| Nonnegativity of losses alone | The model d_1 = 1, d_n = 0 (n > 1) gives zero curve U(r) = (r/2)log(2r−1), whose inverse is concave. | PROVED |
| Scalar data plus exact small rows | A model keeps the first 48 true rows, the amplitude bounds, supermultiplicativity and a mean loss ≥ 0.4037, yet R has an affine branch R(u) = q(1+u) with q = e^m. | PROVED + CERTIFICATE |
| Loss positivity after the first positive loss | d_12 = 0 on all of I_0, because all 12 splits have child modes summing to exactly 8 = b−1. | CERTIFICATE |
| Offset induction for a curvature bound | In the window families tried, the induction needed child-density alignment of order a^{−1/2} + d^{−1/2}, a base at every relative scale, and K ≥ 28 > 4.68. | NUMERICAL |
| Global log-convexity of P(n,·) | Fails at n = 6: P(6,1) = 1, P(6,2) = 4/5, P(6,3) = 19/30. Also Σ_b V(n,b)x^b is not real-rooted for 3 ≤ n ≤ 70 (checked exactly). | PROVED (n = 6) + CERTIFICATE |
| Real-analyticity of R on (0, e^s) | It would make M finite. Without convexity of R it does not force a single point. | PROVED |

## 7. Open problems

The main question is whether B*(A)/A converges; Problem 1 would settle it. Problem 2 would settle it. Problem 3 would exclude an interval of minimizers. Problem 4, with the other hypotheses of §3, would give convergence to max M. Problem 5 is a stronger conjecture. Problems 6–8 concern the fine structure of §9; §9.6 lists what else a proof along these lines would need.

1. Uniqueness. Is M = argmin(g − H) a single point? A sufficient condition: is R(u) = exp Ψ(log u) strictly convex on I_0 = [2.23465, 2.24663]?
2. Curvature. Prove R R'' = 2R'𝓑 − λ rigorously on I_0, with λ the mean normalized loss, together with 2R'𝓑 > λ. Alternatively, prove inf_I R_N'' ≥ η > 0 for all large N.
3. No affine branch. Suppose R(v) = q(1+v) with q = e^m on an open interval J. Take u < U in J, ε = (U−u)/(1+U), and Abel means A_η(w) = ηΣ_{n≥1} d_n(w)R(w)^{1−n}(1−η)^{n−1}. Show that the true split structure forces
       q [ sum_{n≥0} M_n(u)/(q(1+U))^n − q/ε ] > ∫_0^1 t A_{εt}(u + (1−t)(U−u)) dt.
   On such a branch the boundary identity makes the left side at most the right side, so this would be a contradiction. It excludes an interval of minimizers, not isolated ones.
4. Mode quasi-additivity. Is there D with |β_n − 1 − β_a − β_d| ≤ D for all a + d = n−1 and all maximizing degrees, uniformly for h = log u near logit M? Numerically D = 2 for n ≤ 6000.
5. Beatty form. Is B*(n) = ⌊cn + d⌋ for all n ≥ 10, with d ≈ 0.6331? This holds for 10 ≤ n ≤ 6000 with c ∈ [0.69141915, 0.69141965] (NUMERICAL).
6. Beatty form of the tilted modes. Prove that β_n(h) − (n + 1)Ψ'(h) is bounded for h near logit M, and that its Cesàro mean is Ψ''(h)/Ψ'(h) − 1 (numerically: β_n + 1 − (n + 1)Ψ' lies in an interval of length 1 with mean Ψ''/Ψ' ≈ 0.545).
7. Sign rule and saturation. Prove that the resonance at p/q has the sign of B₂({qθ(p/q)}), and that the one-sided limits of n·gap at p/q are finite, with a bound uniform in q (§9.5).
8. Scaling limit. Prove that k(ℓ^k_b − x₀), as a function of the residue (k+1)p mod q and the count offset, converges along ln k to a solution of the map of §9.5 item 7, and that the map has a unique attracting stationary state within each basin (several stationary branches exist).

## 8. Numerical data and verification

The constants below are floating-point estimates (NUMERICAL), not certificates, except where marked.

| Quantity | Value | Range of data |
|---|---|---|
| c = lim B*(n)/n (conjectured) | 0.69141956 | n ≤ 9500 |
| e^m (= R' at contact if R is differentiable there) | 0.7836087–0.7836097 (CERTIFICATE, from the bounds on m) | bounds on m, §2 item 5 |
| −g''(c) vs 1/(c(1−c)) | 2.66 vs 4.69 | n ≤ 6000 |
| R'' at u = 2.24 | 0.0826 | n ≤ 3000 |
| Mean normalized loss λ | 0.3096 (range of δ_n: [0, 0.89]) | 100 ≤ n ≤ 3000 |
| Mode quasi-additivity constant D | 2 | n ≤ 6000 |

These certificates were rerun from the project archive on 26 November 2026; the certified optima for A = 6000 and 9500 were not: exact integer DP for n ≤ 48; the interval certificate for M with its strip induction; the validated ODE enclosures for R_32'' and R_64''; the exact check of the d_12 = 0 counterexample.

The certificate for M relies on certified binary80 tables for n ≤ 12000, with a proved error factor of 1 + 10^{−8}. Code and outputs are available on request.

A Lean 4 formalization of the problem statement, the finite checks and the reduction to uniqueness is at https://github.com/Halil-Ekici/placeit-lean (commit 3941fb2).

AI assistance. The proofs, certificates and code in the project archive were produced in research sessions with AI models (GPT-6.2 Astra, Claude Opus 5.5 and Gemini), which the author set up and coordinated. Cross-checks were also run by AI models. Section 9 was produced on 4–5 December 2026 with Claude models (Claude Fable 5.2 coordinating Claude Opus agents) and checked only by further AI referee passes with independent code. Not covered by any referee pass: §9.4, parts of §9.5 items 2, 4 and 6, and the long runs behind §9.5 item 4. The data of §9 are floating-point rows for n ≤ 40000 and multiscale runs beyond. No claim has yet been checked by a human expert.

## 9. Fine structure of the rows

This section records what the rows look like at the scale of single entries. Nothing here settles the main question. It was added on 5 December 2026 and is less mature than §1–§8: the proofs referred to are in the project files and were checked only by AI referee passes (see §8). It explains why the question is hard, and it gives several laws that hold to high numerical precision and that any proof would have to reproduce.

Notation. The levels of row n are α_n(b) = log V(n, b+1) − log V(n, b). For log-concave rows they decrease in b. N_n(x) = #{b : α_n(b) ≥ x} is the counting function, so the mode at tilt h is N_n(−h). The normalised gap is s = n·(α_n(b−1) − α_n(b)); near density 0.6914 it is about 2.66, and uniqueness of the minimiser follows if it stays below 1/(t(1−t)) ≈ 4.68 near M in the averaged sense of 9.1.

### 9.1 An almost-everywhere criterion (PROVED)

Ψ is convex, so Ψ'' is a nonnegative measure. With Ψ_n = (1/n) log Z_n(e^h) one has Ψ_n'' = Var_n(h)/n and, by Fatou, for h₁ < h₂

    Ψ'(h₂) − Ψ'(h₁) ≥ ∫_{h₁}^{h₂} liminf_n Var_n(h)/n dh.

Hence M is a single point as soon as liminf_n Var_n(h)/n > σ(h)(1 − σ(h)) for Lebesgue-almost every h in an interval containing logit M. Tilts in a null set, in particular single resonant tilts, play no role.

### 9.2 Exact one-step structure (PROVED)

For a split a + d = n − 1 let W_a(c) = max_j V(a, j)V(d, c − j), with merged levels m^a_c = log W_a(c+1) − log W_a(c) and posterior weights q_a(c) = W_a(c)/Σ_{a'} W_{a'}(c).

1. Merge. The level list of W_a is the sorted union of the level lists of rows a and d; counting functions add.
2. Parent level. α_n(c+1) = log((c+1)/(c+2)) + log Σ_a q_a(c) e^{m^a_c}. Each parent level is a weighted average of one selected child level per split, plus a fixed shift.
3. Gap identity. With r_a = e^{m^a_{b−1}} and 1 − γ_a = e^{m^a_b − m^a_{b−1}}: r_n(b+1)/r_n(b) · b(b+2)/(b+1)² = E_q[r²(1 − γ)]/(E_q r)². Consequently the parent gap is at most a posterior average of the merged gaps at the same index.
4. Neutrality. Suppose that on a level interval the children satisfy N_a = ⌊X_a⌋, N_d = ⌊Y_a⌋ with X_a + Y_a = S the same for every split. Then the parent level at index c+1 equals log((c+1)/(c+2)) + log[∫₀¹ e^{S⁻¹(c+1+u)} du − ∫ e^x Δ_c dx], where Δ_c(x) = Σ_a q_a(c)·1[{X_a} > {S}] − (1 − {S}) is a weighted discrepancy of the phases {X_a}. If the phases equidistribute, the parent is a phase-free function of the index.
5. Marginal stability. In the norm ∫|N − N'| dx (equivalently the sum over indices of level differences) the parent step is a contraction with constant exactly 1; a common re-tilt attains it. The phase discrepancy is O((log n)²/n) in L¹(dx) but of order 1/q in sup norm at levels of rational density p/q.

6. Selection rule (for exactly Beatty children with a common ψ and constant θ). Put κ_a = (a+1)/(n+1), v_c = (c+1+2θ)/(n+1) and φ_a(c) = {(a+1)v_c − θ}. The merged element m^a_c comes from row a exactly when φ_a(c) > 1 − κ_a, and exactly half of the ordered splits select their own row. In level coordinates the parent deviation is the mean over splits of one selected child deviation, plus the Beatty source, plus a remainder that is a dipole inside clusters of nearly coincident levels.
7. Comparison principle (clean model: uniform split weights and the arithmetic mean of the merged levels). If two solutions satisfy ℓ^k_j ≤ L^k_j + δ for all k < n₀, the same holds for all n ≥ n₀, provided both solutions use the same top level ℓ^n_0. A uniform shift is preserved exactly, so the principle gives no contraction. NUMERICAL: one clean step reproduces the exact parent to 7·10⁻⁵ parent gaps at n = 3000.
8. Tree form. V(n, b) is the maximum over adaptive allocations of E_T Π_{v∈S} (m_v/k_v), where T is a random binary search tree on n nodes, S is the ancestor-closed set of nodes that receive budget, m_v is the size of the subtree at v and k_v the budget inside it. With a sum over allocations in place of the maximum the value is the binomial coefficient.

Consequence: no induction over n at a fixed tilt can gain anything by itself. The free direction is a change of the limit density.

### 9.3 Beatty form of the rows (NUMERICAL, n ≤ 40000)

Let Z_n(x) be the piecewise-linear interpolation of the counting function with Z_n(α_n(b)) = b + 1. At every non-resonant level x in the density range [0.64, 0.745],

    Z_n(x) = (n + 1)·ψ(x) − θ(x) + O(10⁻⁵),   θ = 1/2 − Ψ''/Ψ',

with ψ(x) = Ψ'(−x). Equivalently the tilted mode is β_n(h) = ⌊(n + 1)Ψ'(h) − θ(h)⌋ for all n ≤ 20000, and inside one row the continuous vertices of the two children add up to the same value for every split (spread 2·10⁻⁴). Near density 0.6914, θ ≈ −0.044.

Residual. After removing every component of the form (k+1)C(x) − Θ(x) + G(x)/(k+1) shared by rows of comparable size, the deviation r_a of row a at its own levels satisfies (a+1)·rms r_a ≈ 0.1–0.5 for 10 ≤ a ≤ 39999 at non-resonant densities. About 70% of it is a smooth function of the row's own Beatty phase. Row by row it is correlated with the one-step source of 9.5 computed for ideal children (correlation 0.74–0.99 at rationals once n ≳ q², about 0.4–0.97 at generic densities, depending on the nearest rational), with a regression factor 0.2–0.9 at generic densities and 0.5–1.05 at rationals. Reading (HEURISTIC): the fine deviation of a row from the Beatty form is the near field of the rationals with q² of the order of the row size.

Heuristic derivation. If the children are Beatty with parameters (ψ, θ), the merged continuous count is (n + 1)ψ − 2θ. Averaging over the splits adds 1/2, and the shift log((c+1)/(c+2)) removes Ψ''/Ψ' counts. Self-consistency gives θ = 1/2 − Ψ''/Ψ'. This holds for every ψ: the recursion does not determine ψ at this level.

### 9.4 Two laws that follow (NUMERICAL, n ≤ 20000, generic tilts in [0.62, 0.98])

With R(u) = exp Ψ(log u), K_n = M_n/Rⁿ, τ = Ψ', v = Ψ'':

1. Amplitude. c_∞(h) = lim [2 log M_n(e^h) − log M_2n(e^h)] exists, equals log R'(e^h) to 10⁻⁷, and n(c_n − c_∞) = −(1/(2v))(ρ_n² − 1/12), where ρ_n is the distance from the continuous vertex of row n to the nearest integer. For h in [0.80408, 0.80945], which covers log I_0 of §3, c_∞ is strictly increasing with slope 0.2345. (Strict monotonicity of c_∞ on an interval is equivalent to strict convexity of R there, given c_n → log R'.)
2. Mean Bellman loss. λ = (R'²/2)·(1/(12v) + v/τ²), within 10⁻³ of the measured value (0.30966 against 0.30968 at h = 0.8068). Together with the curvature identity of §5 this is a quadratic equation for Ψ'' in terms of 𝓑; its larger root reproduces the measured Ψ'' to 10⁻³.

Both laws fail near strong resonances (by up to 20% at density 2/3). They do not give a proof: 𝓑 is not an independent input, and the value of the loss rests on the equidistribution of the Beatty phase.

### 9.5 Rational resonances (NUMERICAL, with a PROVED one-step source)

At a level of density p/q the child phases lie on a lattice of q points and the neutrality of 9.2 fails by a term of order q⁻².

1. One-step source (PROVED for exactly Beatty children and uniform split weights). The displacement of the parent level at offset μ from the rational point, in parent-gap units, tends as n → ∞ to

       D_∞(μ) = (1/(2q²)) ∫₀¹ [B₂({qεμ − qθ}) − B₂({qε(μ + 1) − qθ})]/(ε(1 − ε)) dε,

   with |D_∞| ≤ (1 + ln 4q)/(4q²) and, at the parent's own levels, far-field tail (B₂({qθ})/q²)·ln((μ + 1)/μ). Here B₂ is the second Bernoulli polynomial. The bound holds for the limit; at finite n it holds only once n is large compared with q² (for n ≲ q² the one-step displacement can be more than ten times larger).
   A bound valid for every n ≥ 8 and every density (PROVED, same hypotheses): |D(n, v)| ≤ Σ K_q^{(n)}((n+1)(v − p/q)) + O(ln n/n), where the sum runs once over each reduced fraction p/q = round(mv)/m with m ≤ (n+1)/4, and K_q^{(n)}(μ) ≤ ((n+1)/n)·min{(ln(4πq) + 11)/(6q²) + 0.095/q², π/(6q²·dist(0, [μ, μ+1]))}. The large values at n ≲ q² come from neighbouring rationals. The sum of the sources over dyadic scales is finite at every density v with Σ_m ln(4πm)·ln⁺(1/‖mv‖)/m² < ∞, which holds for almost every v; at rationals the bound diverges, and so does the sum of |D| for generic θ. The bound is loose (a factor 3–80 in tests) and does not see the sign.
2. Sign rule (NUMERICAL; the one-step far-field source has this sign by item 1, but that the accumulated drift follows it is not proved). The gaps near p/q grow (bad sign) exactly when B₂({qθ}) > 0, that is when qθ is within 1/2 − 1/√12 ≈ 0.2113 of an integer. Checked on all 73 rationals with q ≤ 40 and density in (0.616, 0.766): 69 agree; the four exceptions have |B₂({qθ})| ≤ 0.011.
3. Strength. The drift of the normalised gap is ds/d ln n ≈ 4.5·B₂({qθ})/q² (constant between 3.6 and 5.3; fitted exponent 2.08 for q ≥ 15). In the linear reduced recursion the relative gap G obeys G = σ + 2∫σ d ln n (PROVED), so the rate at a fixed distance from the rational point is twice the mean source at the inner edge: the rate is a near-field quantity and the far-field tail of item 1 only adds a bounded profile. The mean source of the j-th gap built from data above the rational point is Λ_j·B₂/q² to leading order in 1/q, with Λ₁ = 3 ln(4/3), Λ₂ = 9 ln 3 − 14 ln 2 and ΣΛ_j = 2 ln 2 (pointwise limit PROVED, the average for j = 1 NUMERICAL). This gives the parameter-free size K = 2Λ₁s ≈ 4.7 at s ≈ 2.7, against the fitted 4.83; the data cannot distinguish K ∝ s from K constant.
4. Saturation. Followed to n = 10¹⁴–10¹⁸ with a multiscale solver (the exact recursion with interpolation of large children inside their residue class; checked against exact rows up to n = 40000 to 1.6·10⁻³), all 31 rationals examined stop drifting, including 1/2, 1/3, 1/4, 2/5, 3/5, 4/5, 5/6 and 3/7. At 2/3 the gap tends to 3.44 below and 4.08 above the rational point (background 2.75; the binomial value there is 4.5); at 3/4 to 2.95 and 3.21. No rational shows growth linear in n, which would be a corner of g.
5. Feedback law. Let s_L be the gap on the lower-density side of the rational point and u_L = {q(1/2 − 1/(t·s_L))}. For q ≥ 11 and n ≳ 2·10⁵, ds_L/d ln n = K·B₂(u_L)/q² with K ≈ 4.83 (at n ≤ 4·10⁴ the one-sided gaps do not follow it: wrong sign at 13/19, 16/23 and 25/36, two to four times faster at 8/11 and 13/20); integrated from n = 2·10⁵ it reproduces s_L to 0.0015 over nine to ten decades. The drift moves u_L to a stable zero and stops there, so the one-sided change of the gap is at most about 2.1/q. For q ≤ 7 this law is only qualitative: the zero depends on p/q (0.190–0.203) and the approach to it is up to three times faster or slower. The upper side is determined by the lower side.
6. Inside the certified interval of §2 the smallest denominators are 55, 68, 81, 94, 107, 120. By the sign rule 47/68 and 65/94 have the bad sign. The predicted drift is at most 1.5·10⁻⁴ per unit of ln n, and the predicted total change of the gap at any of them is below 0.04 on the lower side.
7. Scaling limit at a rational (clean model; PROVED in the form: any limit satisfying a scaling hypothesis and a count bound solves the map below; existence of the limit is not proved; tested NUMERICALLY). With ρ_k = (k+1)p mod q, count offset w = b + 1 − (k+1)p/q and scaled position X_k(w) = k(ℓ^k_b − x₀), the near field satisfies

       X_T(ρ, w) = −1/t + ∫₀¹ dα (1/q) Σ_{ρ_a} Sel_{w−1}[X_{T+ln α}(ρ_a, ·)/α ⊎ X_{T+ln(1−α)}(ρ − ρ_a, ·)/(1−α)],   T = ln n,

   where Sel_M is the element of the sorted union whose merged count offset is M. Iterated in T, without simulating rows, this map reproduces the long runs: the saturated gaps at 2/3, 3/4, 4/5, 5/6 and 1/3 to 10⁻³–10⁻⁴ (3.4357 and 4.0806 at 2/3), the drift rates to about 1% for q ≤ 7 (1–10% low for q = 11–13), the approach exponents (0.354 against 0.360 at 2/3) and the stopping phases. An independent solver confirms the values at 2/3 and 3/4 to 2·10⁻⁴. The saturated state is an attracting fixed point of the map, reached at 2/3 from initial far-field gaps between about 2.75 and 4.5; initial gaps near 2.0–2.2 lead to a second stationary state (1.96, 2.01), the next branch of the phase; the mismatch at the rational point is absorbed by a boundary layer on the first two levels below it. The map is order-preserving (PROVED), so stationary sub- and super-solutions would give a rigorous cap; none has been found.
8. Accumulation at generic densities (NUMERICAL, negative). The one-step sources superpose linearly over rationals, but their accumulation through the averaged kernel of item 3 does not describe the true rows between n = 5000–10000 and n = 40000 (for window-mean gaps the correlations are at most about 0.3–0.5 depending on the treatment of θ and the window, with slopes 0.06–0.6, and the predicted signal at generic windows is 4–15 times smaller than the measured change). With a window edge on 11/16 the predicted change is +2.5·10⁻⁴ and the measured one −3·10⁻⁵; that prediction is entirely the displacement of the single level at the rational point, a shift of the count, not a drift of the gap. Reading (HEURISTIC): the selection of 9.2 item 6 is deterministic, its effect is of first order, and for children of size below √n the linearised formula is invalid. This is consistent with item 5: the K·B₂/q² law sets in only near n = 2·10⁵.

So the second derivative of g is not continuous: numerically it has a jump or cusp at every rational density, of size decreasing with the denominator. This is consistent with two further numerical observations: the higher cumulants of the tilted rows grow near rational tilted densities, and the zeros of Z_n approach the positive real axis at distance of order n^{−1/2}.

### 9.6 What a proof would need

The deviation of a row from the Beatty form at a generic density is mostly the near field of nearby rationals (9.3), so stability at Diophantine densities and the resonance theory are one problem. Three statements are missing.

1. At a single rational: the scaling hypothesis of 9.5 item 7 with error bounds for n ≫ q², and a contraction or barrier argument for the scaling-limit map. This would give the saturation with a bound uniform in q.
2. Between rationals: control of the regime n ≲ q², where the scaled window around p/q contains the near fields of its Farey neighbours, and of the forcing by neighbouring rationals at later scales.
3. At generic densities: the exact effect of the children of size below √n, for which no linearisation is valid, in a form that makes the deviations summable over scales. Away from rationals a linear bound would suffice: the logarithmic cusp of a resonance exceeds the available margin only within about exp(−2.7q²) of p/q (HEURISTIC). Inside these cores the saturation of statement 1 is needed, and they cannot be discarded, because a flat piece of J could lie in one.

Without saturation g'' would have a bad-sign logarithmic singularity on a dense set and J would fail to be convex on very small windows.

Further closed routes, in addition to §6 (with proofs or countermodels in the project files): worst-case inductions at a fixed tilt; convergence of B*(n)/n from the soft inequalities alone; a self-improving scheme through the curvature identity; a perturbative bootstrap around the Beatty form (small children are never perturbative); the hypothesis that a row's deviation is uncorrelated with its own Beatty phase (false numerically, 9.3); comparison with phase-free relaxations (continuous budgets, ℓ^p interpolation between the sum and the maximum), which converge to g uniformly but do not control its curvature.

Equivalent form of the target. With θ = 1/2 − ψ'/ψ, the inequality ψ' > ψ(1 − ψ) reads θ < ψ − 1/2; near density 0.6914 this is −0.044 against 0.191.

## References

1. P. Ruiz Cuevas, C. Chock, B. Subercaseaux. A Mathematical Analysis of PlaceIt: A Game of Perfect Online Sorting. In Computers and Games 2024, Lecture Notes in Computer Science, Springer, 2025, pp. 185–196. DOI 10.1007/978-3-031-86585-5_15. They study the finite game and a continuous variant. We found no treatment of the asymptotic hardest ratio there or elsewhere; this is not a complete literature search.
