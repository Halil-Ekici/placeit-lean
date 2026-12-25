# The hardest box ratio in PlaceIt — reductions and an open question

Halil İbrahim Ekici · draft research note, 28 November 2026; last revised 10 December 2026. The mathematics was developed through close human–AI collaboration and has not yet been vetted by an independent domain expert (see §8); for that reason every claim carries a status label.

Based on revision 47 of the working document, with a link to the Lean repository added in §8. Section 9 and Problems 6–8 were added on 5 December 2026; Section 10 and Problems 9–11 on 8 December 2026; §10.7 and Problem 12 on 10 December 2026.

## Abstract

The main question is still open: does B*(A)/A converge, where B*(A) is a box count that makes PlaceIt hardest? Numerically the limit appears to be c ≈ 0.69141956.

What we can prove:
- Every accumulation point of B*(A)/A lies in the certified interval (0.690848, 0.691988).
- The limit exists if a one-dimensional variational problem, defined by the limit shape g (which has no known closed form), has a unique minimizer. Strict convexity of a related function R on a short interval would be enough.
- The pressure has a Riccati formulation with computable truncations. For two truncations we certify strict convexity on the relevant interval.
- An exact boundary identity holds with no extra hypotheses.

We also record countermodels that rule out several natural proof strategies, and precise open problems. Section 9 describes the fine structure of the rows (Beatty form, rational resonances and their saturation), mostly numerically; it does not settle the question. Section 10 compares consecutive rows: a proved monotonicity of P, a conjectured interlacing of the rows and two conjectured inequalities for an entropy normalisation of V, one of which would make g − H convex. It also states a conjectured additivity of the tilted modes across a cut (§10.6); with strict log-concavity of the rows and the entropy inequality near M it would settle the main question through a conditional result of §3. Finally, §10.7 states a conjectured submultiplicativity of the winning probability, P(a+d, i+j) ≤ P(a,i)·P(d,j), with no violation for a + d ≤ 400; it would make g − H convex and reduce uniqueness to excluding a flat piece.

Status labels. PROVED means a complete proof exists in the project archive. CONDITIONAL means proved under stated hypotheses. CERTIFICATE means a finite computation with outward-rounded or exact arithmetic. NUMERICAL means floating-point evidence only. HEURISTIC, used in §9 and §10 only, marks a non-rigorous argument.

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
4. Localization (PROVED). Put F = g − H, m = min F and M = argmin F. Then (1/n) log P(n,k) → F(k/n) uniformly, and dist(B*(n)/n, M) → 0 for every choice of minimizers. Moreover M = σ(argmin J) with J(h) = Ψ(h) − log(1+e^h) and σ(h) = e^h/(1+e^h) the logistic function, and g is differentiable at every point of M.
5. Certified interval (CERTIFICATE). M ⊂ (0.690848, 0.691988) and −0.24384547 < m < −0.24384431. The previous interval was (0.690644, 0.692207).

The interval improvement in item 5 rests on a geometric-mean recursion (PROVED). Fix 0 < t < 1 and put U(m,k) = V(m−1, k−1). Let A_m be the geometric mean of U(m, ⌊tm⌋) and U(m, ⌊tm⌋+1), with weights 1 − {tm} and {tm}. Then

    (tm − 1) A_m ≥ sum_{i=1}^{m-1} A_i A_{m-i}   (m ≥ 1).

The proof couples the rounding of all children through one uniform shift X, so that the child degrees add up exactly. Feeding certified lower bounds for the first 5001 rows into this recursion gives g(0.6905) ≥ 0.37485599068 and g(0.6925) ≥ 0.37324203707. These two values cut off both ends of the old interval.

## 3. Reduction to uniqueness

It suffices to show that M is a single point. If it is, item 4 of §2 gives lim B*(A)/A = that point for every choice of minimizers (PROVED).

Support-line form (PROVED). Let R(u) = exp Ψ(log u). Then for every u > 0

    R(u) ≥ e^m (1+u),   R(u) = e^m (1+u)  ⇔  u/(1+u) ∈ M.

Ψ is convex in h = log u, but convexity of R in u is not proved (it would follow from the conjecture (PS) of §10.7). If R is strictly convex on I_0 = [2.23465, 2.24663], the line touches R at most once and M is a single point. M contains a nondegenerate interval exactly when R = e^m(1+u) on a subinterval of I_0; then P(n, ⌊tn⌋) is exponentially flat there and g = H + m. Ruling out such an affine branch does not by itself exclude several isolated minimizers.

Probabilistic form (PROVED). J(h) = lim (1/n) log E[P(n, Bin(n, σ(h)))], where σ is the logistic function of §2. Uniqueness says J has a single global minimizer; this rules out both a flat stretch at the minimum and several separate minima.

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
| Offset induction for a curvature bound | In the window families tried, the induction needed child-density alignment of order a^{−1/2} + d^{−1/2}, a base at every relative scale, and K ≥ 28 > 4.69. | NUMERICAL |
| Global log-convexity of P(n,·) | Fails at n = 6: P(6,1) = 1, P(6,2) = 4/5, P(6,3) = 19/30. Also Σ_b V(n,b)x^b is not real-rooted for 3 ≤ n ≤ 70 (checked exactly). | PROVED (n = 6) + CERTIFICATE |
| Real-analyticity of R on an open interval containing I_0 | It would make M finite (the end points of I_0 are not contact points, §2 item 5). Without convexity of R it does not force a single point. | PROVED |

## 7. Open problems

The main question is whether B*(A)/A converges; Problems 1 and 2 would each settle it. Problem 3 would exclude an interval of minimizers. Problem 4, with the other hypotheses of §3, would give convergence to max M. Problem 5 is a stronger conjecture. Problems 6–8 concern the fine structure of §9; §9.6 lists what else a proof along these lines would need. Problems 9–12 are the conjectures of §10.

1. Uniqueness. Is M = argmin(g − H) a single point? A sufficient condition: is R(u) = exp Ψ(log u) strictly convex on I_0 = [2.23465, 2.24663]?
2. Curvature. Prove R R'' = 2R'𝓑 − λ rigorously on I_0, with λ the mean normalized loss, together with 2R'𝓑 > λ. Alternatively, prove inf_I R_N'' ≥ η > 0 for all large N.
3. No affine branch. Suppose R(v) = q(1+v) with q = e^m on an open interval J. Take u < U in J, ε = (U−u)/(1+U), and Abel means A_η(w) = ηΣ_{n≥1} d_n(w)R(w)^{1−n}(1−η)^{n−1}. Show that the true split structure forces

       q [ sum_{n≥0} M_n(u)/(q(1+U))^n − q/ε ] > ∫_0^1 t A_{εt}(u + (1−t)(U−u)) dt.

   On such a branch the boundary identity makes the left side at most the right side, so this would be a contradiction. It excludes an interval of minimizers, not isolated ones.
4. Mode quasi-additivity. Is there D with |β_n − 1 − β_a − β_d| ≤ D for all a + d = n−1 and all maximizing degrees, uniformly for h = log u near logit M? Numerically D = 2 for n ≤ 6000. §10.6 states a sharper conjecture for a cut without a pivot.
5. Beatty form. Is B*(n) = ⌊cn + d⌋ for all n ≥ 10, with d ≈ 0.6331? This holds for 10 ≤ n ≤ 6000 with c ∈ [0.69141915, 0.69141965] (NUMERICAL).
6. Beatty form of the tilted modes. Prove that β_n(h) − (n + 1)Ψ'(h) is bounded for h near logit M, and that its Cesàro mean is Ψ''(h)/Ψ'(h) − 1 (numerically: β_n + 1 − (n + 1)Ψ' lies in an interval of length 1 with mean 0.545, against Ψ''/Ψ' ≈ 0.544).
7. Sign rule and saturation. Prove that the resonance at p/q has the sign of B₂({qθ(p/q)}), and that the one-sided limits of n·gap at p/q are finite, with a bound uniform in q (§9.5).
8. Scaling limit. Prove that the scaled position k(ℓ^k_b − x₀) of §9.5 item 7, as a function of the residue (k+1)p mod q and the count offset, converges along ln k to a solution of the map of §9.5 item 7, and that the map has a unique attracting stationary state within each basin (several stationary branches exist).
9. Interlacing. Prove (I) of §10.2: α_{n+1}(b+1) ≤ α_n(b) ≤ α_{n+1}(b) for all n and b. This would give log-concavity of every row.
10. Entropy normalisation. Prove (A) of §10.3 for all large n, at least for densities near M: V(n,b)/C°(n,b) is log-convex in b. This would make g − H convex there and reduce uniqueness to Problem 3.
11. Additivity across a cut. Prove (QA) of §10.6: |N_{a+d}(x) − N_a(x) − N_d(x)| ≤ 1 for all a, d and x, where N_n(x) is the number of levels of row n that are at least x. With strict log-concavity of the rows and (A) near M this would give lim B*(A)/A = max M (§10.6 item 4).
12. Submultiplicativity. Prove (PS) of §10.7: P(a+d, i+j) ≤ P(a,i)·P(d,j) for all a, d, i, j, or its one-step form (PS₁). First open cases: P(n+3, b+2) ≤ (5/6)·P(n,b), and v_{i+j} ≤ v_i·v_j for the continuous game. (PS) would make g − H convex on (0,1) and reduce uniqueness to Problem 3.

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

The following certificates were rerun from the project archive on 26 November 2026: exact integer DP for n ≤ 48; the interval certificate for M with its strip induction; the validated ODE enclosures for R_32'' and R_64''; the exact check of the d_12 = 0 counterexample. The certified optima for A = 6000 and 9500 were not rerun.

The certificate for M relies on certified binary80 tables for n ≤ 12000, with a proved error factor of 1 + 10^{−8}. Code and outputs are available on request.

A Lean 4 formalization of the problem statement and the finite checks is at https://github.com/Halil-Ekici/placeit-lean; the version after release v1.0 also has Lean proofs that the recursion gives the game value, of the cut inequalities, of the existence of the shape limit and of localization, and that uniqueness then implies the limit (the certified interval and the error rate of the shape limit are not proved in Lean).

AI assistance. The mathematics in this note was developed through close human–AI collaboration, combining the author's direction, framing and iterative review with AI-assisted derivations, and has not yet been vetted by an independent domain expert; for that reason every claim carries a status label. The proofs, certificates and code in the project archive were worked out in research sessions with AI models (GPT-6.2 Astra, Claude Opus 5.5 and Gemini). Cross-checks were run by AI models. Section 9 was worked out on 4–5 December 2026 with Claude models (Claude Fable 5.2 coordinating Claude Opus agents) and cross-checked by AI referee passes with independent code. Not covered by any referee pass: §9.4, parts of §9.5 items 2, 4 and 6, and the long runs behind §9.5 item 4. The data of §9 are floating-point rows for n ≤ 40000 and multiscale runs beyond. Section 10 was worked out on 5–10 December 2026 in the same way; the parts not covered by a referee pass are marked there.

## 9. Fine structure of the rows

This section records what the rows look like at the scale of single entries. Nothing here settles the main question. It was added on 5 December 2026 and is less mature than §1–§8: the proofs referred to are in the project files, were cross-checked by AI referee passes and have not been vetted by an independent domain expert (see §8). It explains why the question is hard, and it gives several laws that hold to high numerical precision and that any proof would have to reproduce.

Notation. The levels of row n are α_n(b) = log V(n, b+1) − log V(n, b). For log-concave rows they decrease in b. N_n(x) = #{b : α_n(b) ≥ x} is the counting function, so the mode at tilt h is N_n(−h). The normalised gap is s = n·(α_n(b−1) − α_n(b)); near density 0.6914 it is about 2.66, and uniqueness of the minimiser follows if it stays below 1/(t(1−t)) ≈ 4.69 near M in the averaged sense of 9.1.

### 9.1 An almost-everywhere criterion (PROVED)

Ψ is convex, so Ψ'' is a nonnegative measure. With Ψ_n = (1/n) log Z_n(e^h) one has Ψ_n'' = Var_n(h)/n, where Var_n(h) is the variance of b under the weights V(n,b)e^{hb}, and, by Fatou, for h₁ < h₂ (one-sided derivatives where Ψ is not differentiable)

    Ψ'(h₂) − Ψ'(h₁) ≥ ∫_{h₁}^{h₂} liminf_n Var_n(h)/n dh.

Hence M is a single point as soon as liminf_n Var_n(h)/n > σ(h)(1 − σ(h)) for Lebesgue-almost every h in an interval containing logit M. Tilts in a null set, in particular single resonant tilts, play no role.

### 9.2 Exact one-step structure (PROVED; conditional where stated)

For a split a + d = n − 1 let W_a(c) = max_j V(a, j)V(d, c − j), with merged levels m^a_c = log W_a(c+1) − log W_a(c) and posterior weights q_a(c) = W_a(c)/Σ_{a'} W_{a'}(c). Item 1, and every statement below that reads merged levels as child levels, assumes that the child rows are log-concave (certified for n ≤ 400, conjectured in general; §10.2, §10.6).

1. Merge. The level list of W_a is the sorted union of the level lists of rows a and d; counting functions add.
2. Parent level. α_n(c+1) = log((c+1)/(c+2)) + log Σ_a q_a(c) e^{m^a_c}. Each parent level is a weighted average of one selected child level per split, plus a fixed shift.
3. Gap identity. Fix b ≥ 1 and put r_a = e^{m^a_{b−1}}, 1 − γ_a = e^{m^a_b − m^a_{b−1}} and r_n(b) = e^{α_n(b)}; E_q is the average over the splits a with weights q_a(b−1). Then r_n(b+1)/r_n(b) · b(b+2)/(b+1)² = E_q[r²(1 − γ)]/(E_q r)². Consequently the parent gap α_n(b) − α_n(b+1) is at most an average of the merged gaps m^a_{b−1} − m^a_b, one index lower, with weights proportional to q_a(b−1)·r_a².
4. Neutrality. Suppose that on a level interval the children satisfy N_a = ⌊X_a⌋, N_d = ⌊Y_a⌋ with X_a + Y_a = S the same for every split. Then the parent level at index c+1 equals log((c+1)/(c+2)) + log[∫₀¹ e^{S⁻¹(c+1+u)} du − ∫ e^x Δ_c dx], where Δ_c(x) = Σ_a q_a(c)·1[{X_a} > {S}] − (1 − {S}) is a weighted discrepancy of the phases {X_a}. If the phases equidistribute, the parent is a phase-free function of the index.
5. Marginal stability. In the norm ∫|N − N'| dx (equivalently the sum over indices of level differences) the parent step is a contraction with constant exactly 1; a common re-tilt attains it. The phase discrepancy is O((log n)²/n) in L¹(dx) but of order 1/q in sup norm at levels of rational density p/q.

6. Selection rule (for exactly Beatty children with a common ψ and constant θ). Put κ_a = (a+1)/(n+1), v_c = (c+1+2θ)/(n+1) and φ_a(c) = {(a+1)v_c − θ}. The merged element m^a_c comes from row a exactly when φ_a(c) > 1 − κ_a, and exactly half of the ordered splits select their own row. In level coordinates the parent deviation is the mean over splits of one selected child deviation, plus the Beatty source, plus a remainder that is a dipole inside clusters of nearly coincident levels.
7. Comparison principle (clean model: uniform split weights and the arithmetic mean of the merged levels). If two solutions, with levels ℓ^k_j and L^k_j in row k, satisfy ℓ^k_j ≤ L^k_j + δ for all k < n₀, the same holds for all n ≥ n₀, provided both solutions use the same top level ℓ^n_0. A uniform shift is preserved exactly, so the principle gives no contraction. NUMERICAL: one clean step reproduces the exact parent to 7·10⁻⁵ parent gaps at n = 3000.
8. Tree form. V(n, b) is the maximum over adaptive allocations of E_T Π_{v∈S} (m_v/k_v), where T is a random binary search tree on n nodes, S is the ancestor-closed set of nodes that receive budget, m_v is the size of the subtree at v and k_v the budget inside it. With a sum over allocations in place of the maximum the value is the binomial coefficient.

Consequence: no induction over n at a fixed tilt can gain anything by itself. The free direction is a change of the limit density.

### 9.3 Beatty form of the rows (NUMERICAL, n ≤ 40000)

Let Ñ_n(x) be the piecewise-linear interpolation of the counting function N_n with Ñ_n(α_n(b)) = b + 1. At every non-resonant level x in the density range [0.64, 0.745],

    Ñ_n(x) = (n + 1)·ψ(x) − θ(x) + O(10⁻⁵),   θ = 1/2 − Ψ''/Ψ',

with ψ(x) = Ψ'(−x). Equivalently the tilted mode is β_n(h) = ⌊(n + 1)Ψ'(h) − θ(h)⌋ for all n ≤ 20000, and inside one row the continuous vertices of the two children add up to the same value for every split (spread 2·10⁻⁴). Near density 0.6914, θ ≈ −0.044.

Residual. After removing every component of the form (k+1)f₁(x) − f₀(x) + f₂(x)/(k+1) shared by rows of comparable size, the deviation r_a of row a at its own levels satisfies (a+1)·rms r_a ≈ 0.1–0.5 for 10 ≤ a ≤ 39999 at non-resonant densities. About 70% of it is a smooth function of the row's own Beatty phase. Row by row it is correlated with the one-step source of 9.5 computed for ideal children (correlation 0.74–0.99 at rationals once n ≳ q², about 0.4–0.97 at generic densities, depending on the nearest rational), with a regression factor 0.2–0.9 at generic densities and 0.5–1.05 at rationals. Reading (HEURISTIC): the fine deviation of a row from the Beatty form is the near field of the rationals with q² of the order of the row size.

Heuristic derivation. If the children are Beatty with parameters (ψ, θ), the merged continuous count is (n + 1)ψ − 2θ. Averaging over the splits adds 1/2, and the shift log((c+1)/(c+2)) removes Ψ''/Ψ' counts. Self-consistency gives θ = 1/2 − Ψ''/Ψ'. This holds for every ψ: the recursion does not determine ψ at this level.

### 9.4 Two laws that follow (NUMERICAL, n ≤ 20000, generic tilts in [0.62, 0.98])

With R(u) = exp Ψ(log u), τ = Ψ', v = Ψ'':

1. Amplitude. With c_n(h) = 2 log M_n(e^h) − log M_2n(e^h), the limit c_∞(h) = lim c_n(h) exists, equals log R'(e^h) to 10⁻⁷, and n(c_n − c_∞) = −(1/(2v))(ρ_n² − 1/12), where ρ_n is the distance from the continuous vertex of row n to the nearest integer. For h in [0.80408, 0.80945], which covers log I_0 of §3, c_∞ is strictly increasing with slope 0.2345. (Strict monotonicity of c_∞ on an interval is equivalent to strict convexity of R there, given c_n → log R'.)
2. Mean Bellman loss. λ = (R'²/2)·(1/(12v) + v/τ²), within 10⁻³ of the measured value (0.30966 against 0.30968 at h = 0.8068). Together with the curvature identity of §5 this is a quadratic equation for Ψ'' in terms of 𝓑; its larger root reproduces the measured Ψ'' to 10⁻³.

Both laws fail near strong resonances (by up to 20% at density 2/3). They do not give a proof: 𝓑 is not an independent input, and the value of the loss rests on the equidistribution of the Beatty phase.

### 9.5 Rational resonances (NUMERICAL, with a PROVED one-step source)

At a level of density p/q the child phases lie on a lattice of q points and the neutrality of 9.2 fails by a term of order q⁻².

1. One-step source (PROVED for exactly Beatty children and uniform split weights). The displacement of the parent level at offset μ from the rational point, in parent-gap units, tends as n → ∞ to

       D_∞(μ) = (1/(2q²)) ∫₀¹ [B₂({qεμ − qθ}) − B₂({qε(μ + 1) − qθ})]/(ε(1 − ε)) dε,

   with |D_∞| ≤ (1 + ln 4q)/(4q²) and, at the parent's own levels, far-field tail (B₂({qθ})/q²)·ln((μ + 1)/μ). Here B₂ is the second Bernoulli polynomial. The bound holds for the limit; at finite n it holds only once n is large compared with q² (for n ≲ q² the one-step displacement can be more than ten times larger).
   A bound valid for every n ≥ 8 and every density (PROVED, same hypotheses): |D(n, v)| ≤ Σ K_q^{(n)}((n+1)(v − p/q)) + O(ln n/n), where the sum runs once over each reduced fraction p/q = round(mv)/m with m ≤ (n+1)/4, and K_q^{(n)}(μ) ≤ ((n+1)/n)·min{(ln(4πq) + 11)/(6q²) + 0.095/q², π/(6q²·dist(0, [μ, μ+1]))}. The large values at n ≲ q² come from neighbouring rationals. The sum of the sources over dyadic scales is finite at every density v with Σ_m ln(4πm)·ln⁺(1/‖mv‖)/m² < ∞, which holds for almost every v; at rationals the bound diverges, and so does the sum of |D| for generic θ. The bound is loose (a factor 3–80 in tests) and does not see the sign.
2. Sign rule (NUMERICAL; the one-step far-field source has this sign by item 1, but that the accumulated drift follows it is not proved). The gaps near p/q grow (bad sign) exactly when B₂({qθ}) > 0, that is when qθ is within 1/2 − 1/√12 ≈ 0.2113 of an integer. Checked on all 73 rationals with q ≤ 40 and density in (0.616, 0.766): 69 agree; the four exceptions have |B₂({qθ})| ≤ 0.011.
3. Strength. The drift of the normalised gap is ds/d ln n ≈ 4.5·B₂({qθ})/q² (constant between 3.6 and 5.3; fitted exponent 2.08 for q ≥ 15). In the linear reduced recursion the relative gap Γ obeys Γ = ξ + 2∫ξ d ln n, where ξ is the source (PROVED), so the rate at a fixed distance from the rational point is twice the mean source at the inner edge: the rate is a near-field quantity and the far-field tail of item 1 only adds a bounded profile. The mean source of the j-th gap built from data above the rational point is Λ_j·B₂/q² to leading order in 1/q, with Λ₁ = 3 ln(4/3), Λ₂ = 9 ln 3 − 14 ln 2 and ΣΛ_j = 2 ln 2 (pointwise limit PROVED, the average for j = 1 NUMERICAL). This gives the parameter-free size K = 2Λ₁s ≈ 4.7 at s ≈ 2.7, against the fitted 4.83; the data cannot distinguish K ∝ s from K constant.
4. Saturation. Followed to n = 10¹⁴–10¹⁸ with a multiscale solver (the exact recursion with interpolation of large children inside their residue class; checked against exact rows up to n = 40000 to 1.6·10⁻³), all 31 rationals examined stop drifting, including 1/2, 1/3, 1/4, 2/5, 3/5, 4/5, 5/6 and 3/7. At 2/3 the gap tends to 3.44 below and 4.08 above the rational point (background 2.75; the binomial value there is 4.5); at 3/4 to 2.95 and 3.21. No rational shows growth linear in n, which would be a corner of g.
5. Feedback law. Let s_L be the gap on the lower-density side of the rational point, t = p/q, and u_L = {q(1/2 − 1/(t·s_L))}. For q ≥ 11 and n ≳ 2·10⁵, ds_L/d ln n = K·B₂(u_L)/q² with K ≈ 4.83 (at n ≤ 4·10⁴ the one-sided gaps do not follow it: wrong sign at 13/19, 16/23 and 25/36, two to four times faster at 8/11 and 13/20); integrated from n = 2·10⁵ it reproduces s_L to 0.0015 over nine to ten decades. The drift moves u_L to a stable zero and stops there, so the one-sided change of the gap is at most about 2.1/q. For q ≤ 7 this law is only qualitative: the zero depends on p/q (0.190–0.203) and the approach to it is up to three times faster or slower. The upper side is determined by the lower side.
6. Inside the certified interval of §2 the smallest denominators are 55, 68, 81, 94, 107, 120. By the sign rule 47/68 and 65/94 have the bad sign. The predicted drift is at most 1.5·10⁻⁴ per unit of ln n, and the predicted total change of the gap at any of them is below 0.04 on the lower side.
7. Scaling limit at a rational (clean model; PROVED in the form: any limit satisfying a scaling hypothesis and a count bound solves the map below; existence of the limit is not proved; tested NUMERICALLY). With ρ_k = (k+1)p mod q, count offset w = b + 1 − (k+1)p/q and scaled position X_k(w) = k(ℓ^k_b − x₀), where ℓ^k_b are the levels of row k, x₀ is the level of density p/q and t = p/q, the near field satisfies

       X_T(ρ, w) = −1/t + ∫₀¹ dα (1/q) Σ_{ρ_a} Sel_{w−1}[X_{T+ln α}(ρ_a, ·)/α ⊎ X_{T+ln(1−α)}(ρ − ρ_a, ·)/(1−α)],   T = ln n,

   where Sel_y is the element of the sorted union whose merged count offset is y. Iterated in T, without simulating rows, this map reproduces the long runs: the saturated gaps at 2/3, 3/4, 4/5, 5/6 and 1/3 to 10⁻³–10⁻⁴ (3.4357 and 4.0806 at 2/3), the drift rates to about 1% for q ≤ 7 (1–10% low for q = 11–13), the approach exponents (0.354 against 0.360 at 2/3) and the stopping phases. An independent solver confirms the values at 2/3 and 3/4 to 2·10⁻⁴. The saturated state is an attracting fixed point of the map, reached at 2/3 from initial far-field gaps between about 2.75 and 4.5; initial gaps near 2.0–2.2 lead to a second stationary state (1.96, 2.01), the next branch of the phase; the mismatch at the rational point is absorbed by a boundary layer on the first two levels below it. The map is order-preserving (PROVED), so stationary sub- and super-solutions would give a rigorous cap; none has been found.
8. Accumulation at generic densities (NUMERICAL, negative). The one-step sources superpose linearly over rationals, but their accumulation through the averaged kernel of item 3 does not describe the true rows between n = 5000–10000 and n = 40000 (for window-mean gaps the correlations are at most about 0.3–0.5 depending on the treatment of θ and the window, with slopes 0.06–0.6, and the predicted signal at generic windows is 4–15 times smaller than the measured change). With a window edge on 11/16 the predicted change is +2.5·10⁻⁴ and the measured one −3·10⁻⁵; that prediction is entirely the displacement of the single level at the rational point, a shift of the count, not a drift of the gap. Reading (HEURISTIC): the selection of 9.2 item 6 is deterministic, its effect is of first order, and for children of size below √n the linearised formula is invalid. This is consistent with item 5: the K·B₂/q² law sets in only near n = 2·10⁵.

So the second derivative of g is not continuous: numerically it has a jump or cusp at every rational density, of size decreasing with the denominator. This is consistent with two further numerical observations: the higher cumulants of the tilted rows grow near rational tilted densities, and the zeros of the polynomials Z_n(u) of §2 approach the positive real axis at distance of order n^{−1/2}.

### 9.6 What a proof would need

The deviation of a row from the Beatty form at a generic density is mostly the near field of nearby rationals (9.3), so stability at Diophantine densities and the resonance theory are one problem. Three statements are missing.

1. At a single rational: the scaling hypothesis of 9.5 item 7 with error bounds for n ≫ q², and a contraction or barrier argument for the scaling-limit map. This would give the saturation with a bound uniform in q.
2. Between rationals: control of the regime n ≲ q², where the scaled window around p/q contains the near fields of its Farey neighbours, and of the forcing by neighbouring rationals at later scales.
3. At generic densities: the exact effect of the children of size below √n, for which no linearisation is valid, in a form that makes the deviations summable over scales. Away from rationals a linear bound would suffice: the logarithmic cusp of a resonance exceeds the available margin only within about exp(−2.7q²) of p/q (HEURISTIC). Inside these cores the saturation of statement 1 is needed, and they cannot be discarded, because a flat piece of J could lie in one.

Without saturation g'' would have a bad-sign logarithmic singularity on a dense set and J would fail to be convex on very small windows.

Further closed routes, in addition to §6 (with proofs or countermodels in the project files): worst-case inductions at a fixed tilt; convergence of B*(n)/n from the soft inequalities alone; a self-improving scheme through the curvature identity; a perturbative bootstrap around the Beatty form (small children are never perturbative); the hypothesis that a row's deviation is uncorrelated with its own Beatty phase (false numerically, 9.3); comparison with phase-free relaxations (continuous budgets, ℓ^p interpolation between the sum and the maximum), which converge to g uniformly but do not control its curvature.

Equivalent form of the target. With θ = 1/2 − Ψ''/Ψ' as in 9.3, the inequality Ψ'' > Ψ'(1 − Ψ') reads θ < Ψ' − 1/2; near density 0.6914 this is −0.044 against 0.191.

## 10. Consecutive rows and an entropy normalisation

Added on 8 December 2026 (work of 5–8 December). The caveats of §9 apply: the material was cross-checked by AI referee passes and has not been vetted by an independent domain expert, and nothing here settles the main question. Rounds 1–8 of the project worked at a fixed tilt and ended at the rational resonances of §9.5; this section compares row n with row n+1 instead.

Notation. α_n(b) are the levels of §9. ℓ(x) = x log x and κ(m) = ℓ(m+1) − 2ℓ(m) + ℓ(m−1) for m ≥ 1, so κ(1) = 2 log 2 and κ(m) ≈ 1/m. C°(n,b) = nⁿ/(b^b (n−b)^{n−b}) = exp(n·H(b/n)) and E(n,b) = V(n,b)/C°(n,b) = max_p V(n,b) p^b (1−p)^{n−b}.

### 10.1 Probability monotonicity (PROVED)

For all n and 0 ≤ b ≤ n: P(n+1, b) ≤ P(n, b) and P(n+1, b+1) ≤ P(n, b).

Proof (coupling). For the first, the (n,b)-player draws u uniformly from {1, …, n+1}, relabels each arrival x as x + [x ≥ u] and copies an optimal strategy for (n+1, b). The relabelled sequence is a uniform ordered b-tuple from {1, …, n+1} and the map preserves order. For the second, the player feeds u as a first arrival to an optimal strategy for (n+1, b+1), then proceeds as before and deletes the box that received u. The first inequality is attained: P(2r+1, 2) = P(2r+2, 2).

### 10.2 Interlacing of consecutive rows

Conjecture (I). α_{n+1}(b+1) ≤ α_n(b) ≤ α_{n+1}(b) for 0 ≤ b ≤ n−1. Equivalently, V(n,b)V(n+1,b+1) ≥ V(n,b+1)V(n+1,b) and V(n,b+1)V(n+1,b+1) ≥ V(n,b)V(n+1,b+2); the tilted modes of consecutive rows differ by 0 or 1.

1. Evidence. No violation in exact integer arithmetic for n ≤ 370 (CERTIFICATE, one run by an AI referee; an independent exact run covers n ≤ 120), in floating point for all n ≤ 2001 and all b, and in windows around densities 0.6915 and 2/3 for n ≤ 40000 (NUMERICAL).
2. (I) implies that every row is log-concave (PROVED: α_{n+1}(b+1) ≤ α_n(b) ≤ α_{n+1}(b)).
3. Corners (PROVED for all n). The left inequality at b = n−1, through the exact recursion f(n+1) = f(n) + (f(n) − f(⌊n/2⌋))/n for f(n) = V(n, n−1); the right inequality at b ≤ 1 and the left one at b = 0, from closed forms of V(n,1) and V(n,2).
4. (I) is an exact invariant of the clean model of §9.2 item 7 (PROVED): the uniform law on the splits of n is a mixture of the two one-step extensions of the splits of n−1, and counting functions add. For the true recursion the split weights are posteriors and this step is missing.
5. A one-step induction fails (PROVED by exact arithmetic). Let 𝒞 be the class of families with V(k,0) = 1, V(k,1) = k, V(k,k) = 1, log-concave rows and consecutive rows interlacing. Take V(3,·) = 1, 3, 3, 1; V(4,·) = 1, 4, 4, 33/10, 1; V(5,·) = 1, 5, 11/2, 47/10, 33/10, 1. The recursion gives V(6,·) = 1, 6, 12, 31/3, 147/20, 96/25, 1 and V(7,·) = 1, 7, 33/2, 20, 85/6, 463/50, 199/50, 1. Rows 5 and 6 interlace, rows 6 and 7 do not: V(7,4)V(6,3) − V(7,3)V(6,4) = −11/18. This family violates 10.1. With 10.1 added to the hypotheses the step holds for row sizes up to 6 (exact branch and bound, one AI run) and no violation was found up to 16, but the margins found by directed search come close to zero (0.003 in units of a gap, against at least 0.8 on the true rows) (NUMERICAL).
6. The right inequality follows from a stochastic interlacing of the posterior laws of the split point of rows n and n+1 (PROVED). That property holds on the true rows for n ≤ 400 but is not preserved by the recursion under perturbations (NUMERICAL).

(I) is the condition called ratio-dominance in the literature on log-concave sequences (J. L. Gross, T. Mansour, T. W. Tucker and D. G. L. Wang, Log-concavity of combinations of sequences and applications to genus distributions, arXiv:1407.6325; found by an AI literature search, and its abstract names ratio-dominance, but the definition there has not been compared with (I) line by line). We know no version for max-convolutions.

### 10.3 Entropy normalisation (NUMERICAL, with a PROVED implication)

Two inequalities hold on every row tested:

    (A)  α_n(b−1) − α_n(b) ≤ κ(b) + κ(n−b)            (1 ≤ b ≤ n−1),
    (B)  0 ≤ α_n(b) − α_{n+1}(b+1) ≤ κ(b+1)            (0 ≤ b ≤ n−1).

(A) says that E(n,·) is log-convex on 0, …, n. The left half of (B) is part of (I); the right half says that b ↦ [P(n+1,b+1)/P(n,b)]·(1+1/b)^b is non-decreasing, with (1+1/b)^b read as 1 at b = 0.

1. Evidence. Exact integer arithmetic for n ≤ 370 (CERTIFICATE, one AI run; an independent rational run covers n ≤ 110). Floating point for all n ≤ 2001 and all b: the largest ratio of the two sides is 0.99718 for (A), at (n,b) = (2000, 12), and 0.99717 for (B). Window rows for n ≤ 20000 at densities 0.6915 and 2/3, central 40% of each window: largest ratio 0.86 for (A) and 0.889 for (B). (Entries near the lower edge of a truncated window are unreliable and were excluded; this part was not covered by a referee pass.)
2. The same statements with the binomial coefficient C(n,b) in place of C°(n,b), that is log-convexity of P(n,·), fail in a boundary layer b ≲ 1.1·√n (see also §6). With C° the layer disappears.
3. The companion bound α_{n+1}(b) − α_n(b) ≤ κ(n−b) is false (about 710 violations for n ≤ 2000, ratio up to 1.017).
4. Profile. At n = 2000 the ratio of the two sides of (A) is 0.71, 0.98, 0.997, 0.98, 0.88, 0.71, 0.567, 0.327 at b = 1, 3, 10, 100, 600, 1000, 1383, 1700. The maximum over a row tends to 1: its margin decays like 0.43·n^{−2/3}, at b ≈ 0.95·n^{1/3}.
5. Implication (PROVED). If (A) holds for all large n and all b in a density window, then F = g − H is convex on that window. If the window contains M, then M is an interval, and uniqueness reduces to excluding a flat piece of F (Problem 3). The proof uses only the existence of g and 10.1.
6. Tight corner. For fixed b and n → ∞, E(n,b) → v_b·b^b e^{−b}/b!, where v_b is the value of the continuous game with b boxes. So (A) and (B) contain the statement that this sequence is log-convex; by quadrature it is for b ≤ 599, with a margin of about 0.084/b² (NUMERICAL).
7. (A) is not preserved by one step of the recursion (NUMERICAL counterexample). If every child row is replaced by C°(k,·), which satisfies (A) with equality, about half of the gaps of the parent exceed the bound (by up to 12% in the bulk and 44% at b = 3), and the parent is not log-concave at the edge. The true rows satisfy (A) because they have a margin where the aligned phases of §9.5 inflate the gaps: the worst-case inflation of one step is 2 log 2 ≈ 1.39 (uniform weights), against a margin of 1/0.567 ≈ 1.76 at density 0.6914.

### 10.4 Remarks on §5 and §9.4

1. Prefactor of the minimum. By 9.4 item 1, M_n(u) ≈ R'(u)·R(u)ⁿ. At the contact tilt R = e^m(1+u) and R' = e^m, which gives

       min_B P(n,B) ≈ √(2πc(1−c)n) · e^{m(n+1)},   e^m ≈ 0.78361.

   The ratio of the two sides is 1.0082, 1.0040, 1.0007, 1.0001 at n = 50, 100, 500, 2000 (NUMERICAL).
2. The boundary term comes from the smallest rows. With ε_n = M_n/(R'Rⁿ) − 1 one has 𝓑 = R'·Σ_n ε_n. At u = 2.24 the sum is 0.4227; its first terms are 0.2762 (n = 0) and 0.1260 (n = 1), the later ones are at most 0.036 in size, and the partial sums are within 10⁻³ of the limit from n = 20 (NUMERICAL).
3. Criterion. Combining the curvature identity of §5 with the loss law of 9.4 item 2, strict convexity of F at a tilt with τ = Ψ' < 5/6 reads Σ_n ε_n > [1/24 + (1−τ)²/2]/(2τ(1−τ)). At u = 2.24 this is 0.2093 against the measured 0.4227 (HEURISTIC + NUMERICAL; both ingredients are unproved, and near rational densities the tail of the sum converges non-uniformly).
4. The loss law of 9.4 item 2 has a derivation in the ideal Beatty model (PROVED inside the model, not covered by a referee pass). For one split, the cost of forcing the merged count to equal c is the area between the merged counting function and the level c. With the phase of one child uniform, the merged count is a randomised rounding of the continuous count minus one, so the mean cost of a split is (c − Y + 1)²/(2(n+1)Ψ''), where Y is the continuous count at the tilt, whatever the size ratio of the split. Averaging over the rounding error of the parent's mode gives the law.
5. Ψ' reaches 1 at the finite tilt u_c = lim V(n, n−1) ≈ 5.1463 (NUMERICAL, from the recursion of 10.2 item 3 up to n = 2·10⁶). Above it the tilted maximum sits at b = n, so g has the finite slope −log u_c at t = 1.

### 10.5 Temperature interpolation

For ω in (0, 1] define V_ω by the recursion of §1 with (Σ_j (V_ω(a,j)·V_ω(d,b−1−j))^{1/ω})^ω in place of the maximum. ω = 1 gives the binomial coefficients and ω → 0 gives V. This is the ℓ^p interpolation listed among the closed routes of §9.6.

1. log V_ω(n,b) is convex in ω; log Σ_b V_ω(n,b)e^{hb} is jointly convex in (ω, h); ∂_ω log V_ω is the expected total Shannon entropy of the allocation choices j (PROVED).
2. Hence 0 ≤ Ψ_ω − Ψ ≤ 0.25·ω, and M is a single point if J_ω'' ≥ c₀ > 0, with J_ω(h) = Ψ_ω(h) − log(1 + e^h) as J in §2, on a fixed window containing logit M for a sequence ω_k → 0 (PROVED implication; the hypothesis is open).
3. At N = 160 the hardest density moves monotonically from 0.656 at ω = 0.98 to 0.694 at ω = 0, and the ratio of the gap to the binomial gap at the hardest b falls from 0.981 to 0.563. To first order in 1 − ω the hardest density is the maximiser of the split entropy of the binomial model, b/n ≈ 0.6565 at n = 500 (NUMERICAL, not covered by a referee pass).

As noted in §9.6, convergence of Ψ_ω does not control curvature: heuristically a positive ω smooths Ψ at a tilt scale proportional to ω, so the trend of item 3 is not a pointwise law near rational densities.

### 10.6 Additivity of the tilted modes across a cut

Added later on 8 December 2026. N_n(x) = #{b : α_n(b) ≥ x} is the counting function of §9; for a log-concave row, N_n(−h) is the largest degree maximising V(n,b)e^{hb}. All rows with n ≤ 400 are strictly log-concave (CERTIFICATE, exact integer arithmetic, one AI run).

Conjecture (QA). For all a, d ≥ 0 and all real x: |N_{a+d}(x) − N_a(x) − N_d(x)| ≤ 1.

This is the mode quasi-additivity of §3 and Problem 4 for a cut without a pivot (rows a, d and a+d instead of a, d and a+d+1), with the constant 1, at every tilt and for every pair of rows.

1. Evidence. No violation for a + d ≤ 400 (CERTIFICATE, one run by an AI referee: exact integer rows, levels compared in double precision with an exact integer comparison whenever two levels differ by less than 10⁻⁹), nor for a + d ≤ 2001 in floating point (NUMERICAL, not covered by a referee pass). The values −1, 0 and 1 all occur (NUMERICAL). With the pivot, N_{a+d+1} − N_a − N_d takes the four values −1, 0, 1, 2 over all tilts; the value 2 occurs only at densities above 0.73, where θ > 0 (NUMERICAL, not covered by a referee pass).
2. Equivalent forms (PROVED). Let m_0 ≥ m_1 ≥ … be the sorted union of the level lists of rows a and d, and W(c) = max_j V(a,j)V(d,c−j), the lower cut of §2. For log-concave rows (QA) is equivalent to each of:
   (i) m_{c+1} ≤ α_{a+d}(c) ≤ m_{c−1} for all c;
   (ii) V(n,c+1)·W(c−1) ≤ V(n,c)·W(c) and V(n,c)·W(c+2) ≤ V(n,c+1)·W(c+1), with n = a+d;
   (iii) log M_{a+d}(e^h) − log M_a(e^h) − log M_d(e^h) is 1-Lipschitz in h.
   By §2 the function in (iii) takes values in [0, 2C], so the proved cut and amplitude bounds are an integrated form of (QA). In (ii), row a+d lies between two shifts of the max-convolution of rows a and d in the likelihood-ratio order; no equality occurs for n ≤ 400.
3. Consequences (PROVED from (QA) for strictly log-concave rows). N_k + 1 is subadditive and N_k − 1 superadditive in k, so ψ(x) = lim N_k(x)/k exists for every x and |N_k(x) − k·ψ(x)| ≤ 1 for all k ≥ 1. A jump of ψ at x would force a number of levels of row k equal to x that grows linearly in k, so ψ is continuous. Hence Ψ is C¹ with Ψ'(h) = ψ(−h), g has no affine piece, and log M_k(e^h) − kΨ(h) is 1-Lipschitz in h. (The Fekete step for the pivot form is in the project archive, where C¹ was obtained from a flatness hypothesis instead of strict log-concavity.) Conditionally on (QA), the floating-point rows k ≤ 2001 give M ⊂ [0.690926, 0.691600] (NUMERICAL, not covered by a referee pass).
4. Reduction (PROVED implication into the conditional result of §3; one AI referee pass; the conditional result itself is in the project archive). For strictly log-concave rows (QA) gives the mode quasi-additivity of §3 with D ≤ 4, for every tilt, every n and every choice of maximisers. (QA) and (A) of 10.3, the latter for all large n and all densities in a neighbourhood of M, give strict convexity of Ψ near logit M: on an affine piece of Ψ every row would have at most two levels in a fixed interval, which contradicts the gap bound (A). On a tilt interval around logit M inside the certified window of §2 these are the hypotheses of the second sufficient condition of §3. So strict log-concavity of the rows, (QA) and (A) near M together imply lim B*(A)/A = max M. Each of the three is an inequality between entries of the table V with explicit constants and no free parameter. None is proved.
5. (QA) does not by itself give uniqueness of the minimiser: the binomial coefficients, for which g = H, satisfy it (PROVED).
6. A one-step induction fails (PROVED by exact arithmetic, two AI runs). Replace V(3,2) = 5/2 by 7/2 and compute the later rows from the recursion. Rows 0, …, 5 are log-concave, consecutive rows interlace and (QA) holds for every split among them; row 6 is 1, 6, 12, 38/3, 19/2, 9/2, 1 and violates (QA) at the split 3 + 3. This family violates 10.1 already at row 3, where P(3,2) = 7/6 > 1. With 10.1 added no counterexample was found in small searches: in the family V(3,2) = v all hypotheses hold only for v between about 2.5 and 3.0, and there (QA) holds up to n = 40; among random perturbations of the top three rows, 57, 2 and 0 families passed all hypotheses at row sizes 10, 16 and 24, and at size 10 the smallest margin fell to 0.009 in units of a gap, against 0.14 on the true rows (NUMERICAL).
7. Phases (HEURISTIC, NUMERICAL). With the Beatty form of 9.3 one has N_k = ⌊kψ + φ₀⌋ with φ₀ = Ψ' − 1/2 + Ψ''/Ψ'. Then (QA) is 0 ≤ φ₀ ≤ 1 and convexity of g − H is φ₀ ≥ 1/2. Over pairs (a,d) the difference in (QA) equals −1 with frequency φ₀²/2 and +1 with frequency (1−φ₀)²/2. At six generic tilts the two frequencies reproduce φ₀ to within 0.004 (they are 0.27 and 0.035 at the critical tilt, where φ₀ ≈ 0.735). The deviation is 0.005 near the density 19/22 and 0.02 at 6/11, the one rational density tested.

### 10.7 Submultiplicativity of the winning probability

Added on 10 December 2026. Hyp_{N,K,r}(k) = C(K,k)·C(N−K, r−k)/C(N,r) is the hypergeometric law, v_b is the value of the continuous game with b boxes (10.3 item 6), and the upper cut is the inequality V(a+d,b) ≤ Σ_j V(a,j)V(d,b−j) of §2.

Conjecture (PS). For all a, d ≥ 0, 0 ≤ i ≤ a and 0 ≤ j ≤ d: P(a+d, i+j) ≤ P(a,i)·P(d,j).

One game with a+d values and i+j boxes is at least as hard as two independent games played side by side. In the coordinates (b, n−b), the numbers of drawn and of undrawn values, the winning probability is submultiplicative on ℕ². The case d = 1 is 10.1.

1. Equivalent forms (PROVED). (i) V(a+d, b)·Hyp_{a+d,a,b}(i) ≤ V(a,i)·V(d, b−i) for all i: the ratio of the two sides of the lower cut of §2 is at least the hypergeometric probability of that split. Summing over i gives the upper cut, so (PS) is a termwise strengthening of the upper cut. (ii) If an oracle reveals how many of the drawn values are among the a smallest, the game splits into two independent games. (PS) says that every answer leaves the player at least as well off as not asking; the upper cut says so on average. (iii) W(a+d, i+j)·a!·d!·(a+d−i−j)! ≤ W(a,i)·W(d,j)·(a+d)!·(a−i)!·(d−j)!, with the integers W(n,b) = b!·V(n,b) of §1.
2. Evidence. No violation for a + d ≤ 400 (CERTIFICATE: two independent checks, one by an AI referee, on the same table of exact integer rows; all 548 066 700 quadruples with a ≤ d, logarithms compared in double precision, with an exact integer comparison whenever the two sides differ by less than 10⁻⁹ in the logarithm). No violation in floating point for a + d ≤ 2001 on two samples of pairs (a,d), each with all (i,j): 2557 pairs, and 3742 pairs in a run by an AI referee (NUMERICAL). For a + d ≤ 400 equality holds exactly in three cases: i + j ≤ 1; (i,j) = (a,d); and P(2r+2, 2) = P(2r+1, 2) of 10.1. When P(a,i) < 1 and P(d,j) < 1 the ratio P(a+d, i+j)/(P(a,i)·P(d,j)) is at most 4/5 for a + d ≤ 400, with equality only for P(6,4) = 5/9 = (4/5)·P(3,2)².
3. Known cases (PROVED). Iterating 10.1 gives (PS) whenever P(d,j) = 1, that is for j ∈ {0, 1, d} or d ≤ 2, and in general P(a+d, i+j) ≤ min(P(a,i), P(d,j)). The first open case is (d,j) = (3,2): P(n+3, b+2) ≤ (5/6)·P(n,b).
4. Consequence (PROVED implication). If (PS) holds, even up to a factor e^{o(a+d)} uniform in i and j, then F = g − H is convex on (0,1): take a = ⌊λn⌋, i = ⌊t₁a⌋, j = ⌊t₂(n−a)⌋ and apply §2 item 4. As for (A) in 10.3 item 5, M is then a closed interval and uniqueness reduces to excluding a flat piece of F (Problem 3). Moreover R is then convex in u, which §3 leaves open: writing F as the supremum of its affine minorants α₁t + α₀(1−t), one gets R(u) = sup (e^{α₀} + e^{α₁}u). (PS) does not give strict convexity.
5. Size of the margin (NUMERICAL; recomputed by an AI referee from the floating-point rows n ≤ 2001). By 10.4 item 1, at a balanced split near the density c the ratio P(a,i)·P(d,j)/P(a+d, i+j) is about e^m·√(2πc(1−c)·ad/(a+d)). For a = d and i + j = round(2a·0.6914), split as evenly as possible, its logarithm is 2.319, 2.666, 3.011 at a = 250, 500, 1000, against 2.317, 2.663, 3.010 from the formula. Unlike (I), (A) and (QA), which compare neighbouring levels and so need control at relative order 1/n (10.8), (PS) compares winning probabilities of different sizes directly: its margin at large balanced splits grows like half the logarithm of the size, and it is exponential when the two densities differ (as long as F'' > 0 there; F'' ≈ 2.03 near c, §3). By item 4 it is needed only to exponential precision.
6. One-step form. Let the first arrival of the merged game belong to the game (a,i), with s smaller values in its own game and δ smaller values among the d values of the other game. Put H₁ = Hyp_{a−1,s,i−1} and H₂ = Hyp_{d,δ,j}, the laws of the numbers of later arrivals of the two games that are smaller than it. Conjecture (PS₁): for all a ≥ 1, 1 ≤ i ≤ a, d ≥ 0, 0 ≤ j ≤ d, 0 ≤ s ≤ a−1, 0 ≤ δ ≤ d and all m,

       (H₁ * H₂)(m) · P(s+δ, m) · P(a+d−1−s−δ, i+j−1−m)  ≤  max_k [ H₁(k)·P(s,k)·P(a−1−s, i−1−k) ] · P(d,j).

   The left side is the winning probability of a player of the merged game who is told (s, δ), puts the first arrival into box m+1 and then plays optimally; the right side is the value of the same position in the two separate games. (PS₁) implies (PS) (PROVED). Sketch: colour a uniformly random a-subset of the a+d values. Conditionally on the colour counts (i,j), the winning probability of a player who does not see the colours is still P(a+d, i+j). The joint law of the first arrival and of the number of later arrivals below it is a mixture, over the colour of the first arrival and over (s, δ), of the convolutions of H₁ and H₂. The maximum of a mixture is at most the mixture of the maxima, (PS₁) bounds each term, and the recursion of §1 for the two games sums the right sides to P(a,i)·P(d,j). (PS₁) holds for i = 1 (PROVED, from 10.1 and the lower cut) and for a + d ≤ 22 (CERTIFICATE, exact rational arithmetic, 3.2·10⁶ cases with a non-zero left side, one run by an AI referee; a floating-point run agrees). The first open case is the game (3,2) with its middle value arriving first:

       [Hyp_{d,δ,j}(m−1) + Hyp_{d,δ,j}(m)] · P(δ+1, m) · P(d−δ+1, j+1−m)  ≤  P(d,j),

   a lower bound for P(d,j) by two games, on δ+1 and d−δ+1 values with m and j+1−m boxes, which together have two values and one box more than the game (d,j). It holds for d ≤ 110 (CERTIFICATE, 7.1·10⁶ cases, one run by an AI referee: exact integers for d ≤ 60, beyond that the method of item 2; a floating-point run agrees).
7. Continuous corner. For fixed i, j and a, d → ∞, (PS) becomes v_{i+j} ≤ v_i·v_j, because |P(n,b) − v_b| ≤ b²/n (PROVED). By quadrature this holds for i + j ≤ 600; the smallest margin with i, j ≥ 2 is log(v₂²/v₄) = 0.493, and the margin is ½·log(ij/(i+j)) plus a term between 0.37 and 0.50 on this range, about 0.376 when i and j are both large (NUMERICAL, checked in an AI referee pass).
8. Caution: the colour-aware form. By the colouring argument of item 6, P(a+d, i+j) is the mean, over the a-subsets of the values, of the winning probability of a player who does not see the colours. The stronger statement that, for every fixed colouring, even a player who sees the colours wins with probability at most P(a,i)·P(d,j) holds for a + d ≤ 8 (CERTIFICATE, exhaustive over colourings and box counts, exact, one run by an AI referee). It is expected to fail for large n. Call a middle start a sub-game with three values and two boxes whose first arrival is the middle value. Colour the values independently (colour 1 with probability λ) and draw each value independently with probability p₁ or p₂ according to its colour; put p̄ = λp₁ + (1−λ)p₂. Let σ be an optimal colour-blind strategy given by the recursion of §1, and let a colour-aware player copy σ, except that at a middle start whose two neighbours have different colours he bets that the unseen number is the neighbour of the colour with the larger draw probability. He wins with probability exactly E[γ^D·1{σ wins}], where D is the number of middle starts in the play of σ and γ = 1 + λ(1−λ)|p₂−p₁|/(p̄(1−p̄)) (PROVED identity; checked in exact arithmetic for n ≤ 7). Suppose the mean of D over the won plays of optimal blind strategies is at least a fixed multiple of n, uniformly on a window of densities (NUMERICAL: at least 0.007·n at density 0.6914, 0.0034·n at 0.62 and 0.011·n at 0.76, for n ≤ 240). Then the colour-aware player gains an exponential rate linear in |p₂−p₁|, while the bound from the two separate games changes by only o(|p₂−p₁|) wherever Ψ is differentiable at logit p̄, and the colour-aware statement fails for some large n (PROVED reduction to this one unproved lemma; found in an AI referee pass and not checked independently). So a proof of (PS) should average over the colourings before maximising over strategies.

### 10.8 State

The obstruction of §9.6 is unchanged. (I), (A), (B) and (QA) are clean conjectures with margins of order one in most of the row, but their proofs by induction meet the same need: control of the split posteriors at relative order 1/n. (PS) of 10.7 is of a different kind: it compares winning probabilities of different sizes directly and its margin grows with the size. It would give convexity of g − H but not strict convexity, so the obstruction would remain in Problem 3. Further closed routes: a one-step induction for (I) on the class 𝒞, for (A) on any class containing C°, or for (QA) on the class cut out by log-concavity, interlacing and (QA) itself; exact balance of the counting functions k ↦ N_k(x) (pair sums take three values at about half of the levels tested); a bounded "lever defect" (n+1)·rise/gap − (b+1) (it reaches ±80 near densities 1/2 and 2/3 at n ≈ 2000); the bound of 10.3 item 3.

For (PS): the colour-aware form is true for a + d ≤ 8 but is expected to fail for large n (10.7 item 8). Two routes are closed (PROVED by exact arithmetic): (PS₁) with the right side replaced by the posterior average Σ_k H₁(k)·H₂(m−k)·P(s,k)·P(a−1−s, i−1−k)·P(d,j), which is false at (a,i,d,j,s,δ,m) = (1,1,3,2,0,1,0) (1/3 against 5/18); and the extension of (PS₁) to positions after two arrivals, with the right side the best split into separate games consistent with the box counts (false with 8 values; its one-arrival case is a strengthening of (PS₁), with no violation up to 12 values).

## References

1. P. Ruiz Cuevas, C. Chock, B. Subercaseaux. A Mathematical Analysis of PlaceIt: A Game of Perfect Online Sorting. In Computers and Games 2024, Lecture Notes in Computer Science, vol. 15550, Springer, 2025, pp. 185–196. DOI 10.1007/978-3-031-86585-5_15. They study the finite game and a continuous variant.
2. P. Kuklinski, N. Vogel. Blind Number Sequencing. arXiv:2311.16084, 2023. The TikTok challenge on which PlaceIt is based ("20 number challenge"); an optimal strategy for 20 numbers, about 21% better than equal spacing (from the abstract; the full text was not read).

We found no treatment of the asymptotic hardest ratio in [1], in the abstract of [2] or elsewhere; this is not a complete literature search.
