**Weakest D2 step: tilt lemma (3.5) on words of growing length r+1.**

- The excess sigma and the angle error are controlled by S_w <= 2v.
- The final term carries Lambda v^2 <= 4/m, uniformly in r.
- The lemma depends only on n (the matrices stay n x n, and the cycles live on the n-vertex row chain).
- No error found.

**Membership traps.** All checked exactly.

- g_j >= 1/4 > lambda = 1/16.
- Rank-one PSD effects.
- Interior preparations (max|b|/v = 2.503 against the bound 512).
- Reset preparation |gamma x^0/eta| <= 3/8.
- Non-emitted marks are the zero map, which is CP.
- Sample points stay inside (u/4, u/2).

**Universal corollary.**

- Take r = 1 and u = m^-1/2. Then ru <= 2^-64 iff m >= 2^128, Lambda = 1, delta = c m^-3/2.
- For eps <= 2^-512 put m = floor((c/eps)^(2/3)) >= 2^128. Then delta >= eps.
- So W(eps) >= M_eps >= M_delta = m >= (2^-320/eps)^(2/3) - 1.
- The worked example (r = 2, u = 2^-96, m = 2^192) has delta = 2^-610, matching row 1 of the D2 table; reproduced exactly.

## 4. Computations

**verification/d2check.py.** Exact Fraction-complex arithmetic. Cases (m, u, r):

- (2^130, 2^-65, 1)
- (2^140, 2^-70, 2)
- (2^192, 2^-96, 2)
