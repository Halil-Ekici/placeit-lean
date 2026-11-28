# The hardest box ratio in PlaceIt — reductions and an open question

Halil İbrahim Ekici · draft research note, 28 November 2026. Every claim carries a status label.

Based on revision 47 of the working document, with a link to the Lean repository added in §8.

## Abstract

The main question is still open: does B*(A)/A converge, where B*(A) is a box count that makes PlaceIt hardest? Numerically the limit appears to be c ≈ 0.69141956.

What we can prove:
- Every accumulation point of B*(A)/A lies in the certified interval (0.690848, 0.691988).
- The limit exists if a one-dimensional variational problem, defined by the limit shape g (which has no known closed form), has a unique minimizer. Strict convexity of a related function R on a short interval would be enough.
- The pressure has a Riccati formulation with computable truncations. For two truncations we certify strict convexity on the relevant interval.
- An exact boundary identity holds with no extra hypotheses.

We also record countermodels that rule out several natural proof strategies. The note ends with precise open problems.

Status labels. PROVED means a complete proof exists in the project archive. CONDITIONAL means proved under stated hypotheses. CERTIFICATE means a finite computation with outward-rounded or exact arithmetic. NUMERICAL means floating-point evidence only.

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

The main question is whether B*(A)/A converges; Problem 1 would settle it. Problem 2 would settle it. Problem 3 would exclude an interval of minimizers. Problem 4, with the other hypotheses of §3, would give convergence to max M. Problem 5 is a stronger conjecture.

1. Uniqueness. Is M = argmin(g − H) a single point? A sufficient condition: is R(u) = exp Ψ(log u) strictly convex on I_0 = [2.23465, 2.24663]?
2. Curvature. Prove R R'' = 2R'𝓑 − λ rigorously on I_0, with λ the mean normalized loss, together with 2R'𝓑 > λ. Alternatively, prove inf_I R_N'' ≥ η > 0 for all large N.
3. No affine branch. Suppose R(v) = q(1+v) with q = e^m on an open interval J. Take u < U in J, ε = (U−u)/(1+U), and Abel means A_η(w) = ηΣ_{n≥1} d_n(w)R(w)^{1−n}(1−η)^{n−1}. Show that the true split structure forces
       q [ sum_{n≥0} M_n(u)/(q(1+U))^n − q/ε ] > ∫_0^1 t A_{εt}(u + (1−t)(U−u)) dt.
   On such a branch the boundary identity makes the left side at most the right side, so this would be a contradiction. It excludes an interval of minimizers, not isolated ones.
4. Mode quasi-additivity. Is there D with |β_n − 1 − β_a − β_d| ≤ D for all a + d = n−1 and all maximizing degrees, uniformly for h = log u near logit M? Numerically D = 2 for n ≤ 6000.
5. Beatty form. Is B*(n) = ⌊cn + d⌋ for all n ≥ 10, with d ≈ 0.6331? This holds for 10 ≤ n ≤ 6000 with c ∈ [0.69141915, 0.69141965] (NUMERICAL).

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

AI assistance. The proofs, certificates and code in the project archive were produced in research sessions with AI models (GPT-6.2 Astra, Claude Opus 5.5 and Gemini), which the author set up and coordinated. Cross-checks were also run by AI models. No claim has yet been checked by a human expert.

## References

1. P. Ruiz Cuevas, C. Chock, B. Subercaseaux. A Mathematical Analysis of PlaceIt: A Game of Perfect Online Sorting. In Computers and Games 2024, Lecture Notes in Computer Science, Springer, 2025, pp. 185–196. DOI 10.1007/978-3-031-86585-5_15. They study the finite game and a continuous variant. We found no treatment of the asymptotic hardest ratio there or elsewhere; this is not a complete literature search.
