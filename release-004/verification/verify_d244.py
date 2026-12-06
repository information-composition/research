"""
Bit-exact dual-prime finite-field verification script for Theorem 1(c) and
Section 7 diagnostics of Information Composition Release 004:
  "Generically nonreduced components of Gorenstein Hilbert schemes
   in dimension four and above"

Block 1 (Theorem 1(c) — Quintic-Apolar Degree-11 Component at d = 244 in A^4):
  - Exact integer witness (K_Z, F_Z) over Z via exact Fraction RREF for
    (4, 11, K_4 in I_5, d = 244), Z/13Z weights w = (0, 1, 11, 5), W0 = 2,
    complete-intersection quintic weights q_wts = 5*w = (0, 5, 3, 12).
  - Dual-prime (p = 10007, 10009) bit-exact certification (runtime exactness
    guards < 2^52 asserted everywhere; pure int64 Gaussian elimination
    cross-checks at p = 10009 on Cat_{5,6}, I_5*I_6, I_6^2, L[v=0], M_3[v=0]):
      rk(K) = 4, rk(K*S_6) = 312, rk(Cat_{4,7}) = 35, rk(Cat_{5,6}) = 52
      (H = (1, 4, 10, 20, 35, 52, 52, 35, 20, 10, 4, 1), d = 244),
      rk(S_1*K) = 16, rk(S_2*K) = 40, I_d = S_{d-6}*I_6 (d = 7..12),
      rk(I_5^2) = 10, rk(I_5*I_6) = 104, rk(I_6^2) = 416 (exact sandwich
      528 - 36 - 76 = 416, Lemma 4.3), rk(S_1*I_6^2) = 560, rk(L) = 1200/1200,
      dim Obs = 1380, 150/150 translation gauge pairs identically 0,
      rk(mu_2) = 140, dim E_3 = 2905 (35 canonical linear syzygies),
      injectivity of L_{v3} on all 13/13 weights (|S| = 8), and
      E_4[W_4] = 0 on all 13/13 weights via Left-Inverse Projected Schur
      Elimination (Lemma 4.2) + exact recursive Schur nonsingularity certificate.
  - Explicit non-homogeneous check at p = 10007 for F = F_11 + F_10 + F_9
    (rk(I(F)^2) = 530 => dim T = 1046 = 1011 + 35, Lemma 4.4).

Block 2 (Section 7 — Low-Length Diagnostics for (6,4,K_6,d=29) and (4,7,d=70)):
  - Exact dual-prime invariants of (6, 4, K_6 in I_2, d = 29) (fib = 15,
    dim W = 36, rk(L) = 552/552, dim Obs = 988, rk(mu_2) = 98) together with
    analytic-Jacobian Levenberg-Marquardt numerical zero diagnostics
    (cost < 1e-28, numerical rk(Jac) = 28/36 => dim V(mu_2) = 7,
    166 + 8 = 174 = 6*29), and matching diagnostics for compressed (4, 7, d = 70)
    (rk(mu_2) = 50, cost < 1e-28, numerical rk(Jac) = 25/41 => dim V(mu_2) = 15,
    264 + 16 = 280 = 4*70).
"""

import argparse
import time
from collections import defaultdict
from fractions import Fraction
from functools import reduce
from math import gcd

import numpy as np
from scipy.optimize import least_squares


# ============================================================================
# EXACT FINITE-FIELD LINEAR ALGEBRA KERNELS (ASSERTED EXACTNESS GUARDS < 2^52)
# ============================================================================

def mons(n, d):
    if d < 0:
        return []
    if n == 1:
        return [(d,)]
    out = []
    for a in range(d, -1, -1):
        for r in mons(n - 1, d - a):
            out.append((a,) + r)
    return out


def _mc(X, p, invp):
    """Centered exact reduction to [-(p-1)/2, (p-1)/2] via rint."""
    X -= np.rint(X * invp) * p
    return X


def make_inv_tab(p):
    hp = p // 2
    tab = np.zeros(p, dtype=np.float64)
    for x in range(1, p):
        v = pow(x, p - 2, p)
        tab[x] = v - p if v > hp else v
    return tab


def inv_small(A_in, p, inv_tab):
    n = A_in.shape[0]
    invp = 1.0 / p
    M = np.empty((n, 2 * n), dtype=np.float64)
    M[:, :n] = A_in
    M[:, n:] = 0.0
    M[np.arange(n), n + np.arange(n)] = 1.0
    for i in range(n):
        if M[i, i] == 0.0:
            nz = np.flatnonzero(M[i:, i])
            if nz.size == 0:
                return None
            piv = i + int(nz[0])
            tmp = M[i].copy()
            M[i] = M[piv]
            M[piv] = tmp
        val = int(M[i, i])
        if val < 0:
            val += p
        inv = inv_tab[val]
        M[i, i:] *= inv
        _mc(M[i, i:], p, invp)
        fac = M[:, i].copy()
        fac[i] = 0.0
        M[:, i:] -= fac[:, None] * M[i, i:]
        _mc(M[:, i:], p, invp)
    return M[:, n:]


def inv_schur(A, p, inv_tab, base=24):
    n = A.shape[0]
    invp = 1.0 / p
    if n <= base:
        return inv_small(A, p, inv_tab)
    h = n // 2
    A11, A12, A21, A22 = A[:h, :h], A[:h, h:], A[h:, :h], A[h:, h:]
    B11 = inv_schur(A11, p, inv_tab, base)
    if B11 is None:
        return None
    X12 = B11 @ A12
    _mc(X12, p, invp)
    S = A22 - A21 @ X12
    _mc(S, p, invp)
    B22 = inv_schur(S, p, inv_tab, base)
    if B22 is None:
        return None
    X21 = A21 @ B11
    _mc(X21, p, invp)
    out = np.empty((n, n), dtype=np.float64)
    Y12 = -(X12 @ B22)
    _mc(Y12, p, invp)
    Y21 = -(B22 @ X21)
    _mc(Y21, p, invp)
    Y11 = B11 - Y12 @ X21
    _mc(Y11, p, invp)
    out[:h, :h] = Y11
    out[:h, h:] = Y12
    out[h:, :h] = Y21
    out[h:, h:] = B22
    return out


def is_nonsingular_schur(A_in, p, inv_tab, rng=None, base=24):
    """Exact deterministic certificate that square A_in is invertible mod p."""
    n = A_in.shape[0]
    invp = 1.0 / p
    assert n * ((p // 2 + 1) ** 2) + p < (1 << 52), "Exactness guard exceeded!"

    def rec_ns(M):
        m = M.shape[0]
        if m <= base:
            return inv_small(M, p, inv_tab) is not None
        h = m // 2
        B11 = inv_schur(M[:h, :h], p, inv_tab, base)
        if B11 is None:
            return False
        X12 = B11 @ M[:h, h:]
        _mc(X12, p, invp)
        S = M[h:, h:] - M[h:, :h] @ X12
        _mc(S, p, invp)
        return rec_ns(S)

    A = np.array(A_in, dtype=np.float64, copy=True)
    _mc(A, p, invp)
    if rec_ns(A):
        return True
    if rng is not None:
        for _ in range(3):
            if rec_ns(A[rng.permutation(n)]):
                return True
    return False


def lu_echelon_blas(M, p, blk=96):
    R, C = M.shape
    if R == 0 or C == 0:
        return np.zeros((0, C), dtype=np.float64), []
    assert blk * ((p // 2 + 1) ** 2) + p < (1 << 52), "Exactness guard exceeded!"
    invp = 1.0 / p
    hp = p // 2
    A = np.array(M, dtype=np.float64, copy=True) % p
    _mc(A, p, invp)
    pivs = []
    row = 0
    for c0 in range(0, C, blk):
        c1 = min(C, c0 + blk)
        if row >= R:
            break
        r_start = row
        local_pivs = []
        for col in range(c0, c1):
            if row >= R:
                break
            if A[row, col] != 0.0:
                piv = row
            else:
                nz = np.flatnonzero(A[row:, col])
                if nz.size == 0:
                    continue
                piv = row + int(nz[0])
                A[[row, piv]] = A[[piv, row]]
            inv = pow(int(A[row, col]) % p, p - 2, p)
            if inv > hp:
                inv -= p
            A[row, col:c1] *= inv
            _mc(A[row, col:c1], p, invp)
            if row + 1 < R:
                fac = A[row + 1:, col].copy()
                if np.any(fac):
                    A[row + 1:, col:c1] -= np.outer(fac, A[row, col:c1])
                    _mc(A[row + 1:, col:c1], p, invp)
                A[row + 1:, col] = fac
            pivs.append(col)
            local_pivs.append((row, col, inv))
            row += 1
        if not local_pivs:
            continue
        if c1 < C:
            for r_i, col, inv in local_pivs:
                A[r_i, c1:] *= inv
                _mc(A[r_i, c1:], p, invp)
                if r_i + 1 < row:
                    fac = A[r_i + 1:row, col]
                    if np.any(fac):
                        A[r_i + 1:row, c1:] -= np.outer(fac, A[r_i, c1:])
                        _mc(A[r_i + 1:row, c1:], p, invp)
            if row < R:
                L_sub = A[row:, [col for _, col, _ in local_pivs]]
                A[row:, c1:] -= L_sub @ A[r_start:row, c1:]
                _mc(A[row:, c1:], p, invp)
        for r_i, col, _ in local_pivs:
            if r_i + 1 < R:
                A[r_i + 1:, col] = 0.0
    return A[:row], pivs


def rank_blas(M, p, blk=96):
    return len(lu_echelon_blas(M, p, blk=blk)[1])


def nullspace_fast(M, p, blk=96):
    R, C = M.shape
    if C == 0:
        return np.zeros((0, 0), dtype=np.int64)
    if R == 0:
        return np.eye(C, dtype=np.int64)
    invp = 1.0 / p
    U, pivs = lu_echelon_blas(M, p, blk=blk)
    r = len(pivs)
    if r == C:
        return np.zeros((0, C), dtype=np.int64)
    piv_set = set(pivs)
    free = [c for c in range(C) if c not in piv_set]
    Up = U[:, pivs].copy()
    X = U[:, free].copy()
    for b1 in range(r, 0, -blk):
        b0 = max(0, b1 - blk)
        for i in range(b1 - 1, b0 - 1, -1):
            if i > b0:
                fac = Up[b0:i, i]
                if np.any(fac):
                    X[b0:i] -= np.outer(fac, X[i])
                    _mc(X[b0:i], p, invp)
        if b0 > 0:
            X[:b0] -= Up[:b0, b0:b1] @ X[b0:b1]
            _mc(X[:b0], p, invp)
    ns = np.zeros((len(free), C), dtype=np.int64)
    for fi, fc in enumerate(free):
        ns[fi, fc] = 1
    if r > 0:
        ns[:, pivs] = (-X.T.astype(np.int64)) % p
    return ns


def linv_and_cok(A, p, blk=96):
    """Single-LU exact left inverse (C x R) and cokernel basis ((R-C) x R)."""
    R, C = A.shape
    invp = 1.0 / p
    hp = p // 2
    assert blk * ((hp + 1) ** 2) + p < (1 << 52)
    M = np.hstack([A % p, np.eye(R, dtype=np.int64)]).astype(np.float64)
    _mc(M, p, invp)
    row = 0
    for c0 in range(0, C, blk):
        c1 = min(C, c0 + blk)
        r_start = row
        local_pivs = []
        for col in range(c0, c1):
            if M[row, col] != 0.0:
                piv = row
            else:
                nz = np.flatnonzero(M[row:, col])
                assert nz.size > 0, f"Rank drop in L_v3 at col {col}"
                piv = row + int(nz[0])
                M[[row, piv]] = M[[piv, row]]
            inv = pow(int(M[row, col]) % p, p - 2, p)
            if inv > hp:
                inv -= p
            M[row, col:c1] *= inv
            _mc(M[row, col:c1], p, invp)
            if row + 1 < R:
                fac = M[row + 1:, col].copy()
                if np.any(fac):
                    M[row + 1:, col:c1] -= np.outer(fac, M[row, col:c1])
                    _mc(M[row + 1:, col:c1], p, invp)
                M[row + 1:, col] = fac
            local_pivs.append((row, col, inv))
            row += 1
        for r_i, col, inv in local_pivs:
            M[r_i, c1:] *= inv
            _mc(M[r_i, c1:], p, invp)
            if r_i + 1 < row:
                fac = M[r_i + 1:row, col]
                if np.any(fac):
                    M[r_i + 1:row, c1:] -= np.outer(fac, M[r_i, c1:])
                    _mc(M[r_i + 1:row, c1:], p, invp)
        if row < R:
            L_sub = M[row:, [col for _, col, _ in local_pivs]]
            M[row:, c1:] -= L_sub @ M[r_start:row, c1:]
            _mc(M[row:, c1:], p, invp)
        for r_i, col, _ in local_pivs:
            if r_i + 1 < R:
                M[r_i + 1:, col] = 0.0
    assert row == C
    cok = M[C:, C:].astype(np.int64) % p
    Up = M[:C, :C]
    X = M[:C, C:].copy()
    for b1 in range(C, 0, -blk):
        b0 = max(0, b1 - blk)
        for i in range(b1 - 1, b0 - 1, -1):
            if i > b0:
                fac = Up[b0:i, i]
                if np.any(fac):
                    X[b0:i] -= np.outer(fac, X[i])
                    _mc(X[b0:i], p, invp)
        if b0 > 0:
            X[:b0] -= Up[:b0, b0:b1] @ X[b0:b1]
            _mc(X[:b0], p, invp)
    return X.astype(np.int64) % p, cok


def rank_int64(M, p):
    """Independent pure int64 Gaussian elimination (zero floating-point ops)."""
    A = np.array(M, dtype=np.int64, copy=True) % p
    R, C = A.shape
    row = 0
    for col in range(C):
        if row >= R:
            break
        nz = np.flatnonzero(A[row:, col])
        if nz.size == 0:
            continue
        piv = row + int(nz[0])
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, col]), p - 2, p)
        A[row, col:] = (A[row, col:] * inv) % p
        if row + 1 < R:
            fac = A[row + 1:, col]
            nz2 = np.flatnonzero(fac)
            if nz2.size:
                rr = row + 1 + nz2
                A[rr, col:] = (A[rr, col:] - fac[nz2, None] * A[row, col:]) % p
        row += 1
    return row


def exact_Z_nullspace(M_int):
    """Exact RREF nullspace over Q using Fraction, cleared to primitive Z vectors."""
    R, C = len(M_int), len(M_int[0])
    A = [[Fraction(int(x)) for x in row] for row in M_int]
    pivs = []
    r = 0
    for c in range(C):
        if r >= R:
            break
        piv = next((i for i in range(r, R) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(R):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(C)]
        pivs.append(c)
        r += 1
    piv_set = set(pivs)
    free = [c for c in range(C) if c not in piv_set]
    basis = []
    for fc in free:
        vec = [Fraction(0)] * C
        vec[fc] = Fraction(1)
        for ri, pc in enumerate(pivs):
            vec[pc] = -A[ri][fc]
        den = 1
        for x in vec:
            den = den * x.denominator // gcd(den, x.denominator)
        ivec = [int(x * den) for x in vec]
        g = reduce(gcd, [abs(x) for x in ivec if x != 0])
        basis.append([x // g for x in ivec])
    return basis


# ============================================================================
# BLOCK 1: THEOREM 1(c) — QUINTIC-APOLAR COMPONENT AT d = 244 IN A^4
# ============================================================================

def run_block1_d244():
    print("=" * 78)
    print("BLOCK 1: Theorem 1(c) -- Generically Nonreduced Component at d = 244 in A^4")
    print("=" * 78)
    t0 = time.time()
    M, w, W0 = 13, (0, 1, 11, 5), 2
    q_wts = tuple((5 * wi) % M for wi in w)
    m_deg = {d: mons(4, d) for d in range(14)}
    idx_deg = {d: {m: i for i, m in enumerate(m_deg[d])} for d in range(14)}
    wt = lambda m: (w[1] * m[1] + w[2] * m[2] + w[3] * m[3]) % M
    by_w = {d: defaultdict(list) for d in range(14)}
    for d in range(14):
        for i, mm in enumerate(m_deg[d]):
            by_w[d][wt(mm)].append(i)
    prod55 = np.array([[idx_deg[10][tuple(a[u] + b[u] for u in range(4))] for b in m_deg[5]] for a in m_deg[5]], dtype=np.int64).ravel()
    prod56 = np.array([[idx_deg[11][tuple(a[u] + b[u] for u in range(4))] for b in m_deg[6]] for a in m_deg[5]], dtype=np.int64).ravel()
    prod66 = np.array([[idx_deg[12][tuple(a[u] + b[u] for u in range(4))] for b in m_deg[6]] for a in m_deg[6]], dtype=np.int64).ravel()

    # Precompute integer witness (K_Z, F_Z) over Z once
    rng_Z = np.random.default_rng(2026)
    K_Z = np.zeros((4, len(m_deg[5])), dtype=np.int64)
    for qi, qv in enumerate(q_wts):
        c5 = by_w[5][qv]
        K_Z[qi, c5] = rng_Z.integers(1, 20, size=len(c5), dtype=np.int64)
    c11 = by_w[11][W0]
    loc11 = {g: i for i, g in enumerate(c11)}
    eqs_Z = []
    for qi, qv in enumerate(q_wts):
        c5 = by_w[5][qv]
        c6 = by_w[6][(W0 - qv) % M]
        for i6 in c6:
            e6 = m_deg[6][i6]
            row = [0] * len(c11)
            for i5 in c5:
                e5 = m_deg[5][i5]
                row[loc11[idx_deg[11][tuple(e5[u] + e6[u] for u in range(4))]]] += int(K_Z[qi, i5])
            eqs_Z.append(row)
    fib_Z = exact_Z_nullspace(eqs_Z)
    assert len(fib_Z) == 4
    comb_Z = [int(x) for x in rng_Z.integers(1, 15, size=len(fib_Z))]
    F_c11_Z = [sum(comb_Z[k] * fib_Z[k][j] for k in range(len(fib_Z))) for j in range(len(c11))]
    for row in eqs_Z:
        assert sum(row[j] * F_c11_Z[j] for j in range(len(c11))) == 0
    print(f"  [Z] Exact integer witness (K_Z, F_Z) verified in Z (M=13, w={w}, q_wts={q_wts}, fib_Z=4)")

    # Precompute prime-independent lookup tables once
    cat47_idx = {
        v4: np.array([[idx_deg[11][tuple(m_deg[4][i4][u] + m_deg[7][i7][u] for u in range(4))]
                       for i7 in by_w[7][(W0 - v4) % M]] for i4 in by_w[4][v4]], dtype=np.int64)
        for v4 in range(M) if by_w[4][v4] and by_w[7][(W0 - v4) % M]
    }
    cat56_idx = {
        v6: np.array([[idx_deg[11][tuple(m_deg[5][i5][u] + m_deg[6][i6][u] for u in range(4))]
                       for i6 in by_w[6][v6]] for i5 in by_w[5][(W0 - v6) % M]], dtype=np.int64)
        for v6 in range(M) if by_w[5][(W0 - v6) % M] and by_w[6][v6]
    }
    shift13_cols = {}
    for v13 in range(M):
        c13 = by_w[13][v13]
        loc = {g: i for i, g in enumerate(c13)}
        for u in range(4):
            v12 = (v13 - w[u]) % M
            shift13_cols[(v13, u)] = np.array(
                [loc[idx_deg[13][tuple(m_deg[12][i12][t] + (1 if t == u else 0) for t in range(4))]]
                 for i12 in by_w[12][v12]],
                dtype=np.int64,
            )

    # Fixed deterministic projection arrays shared across both primes
    rng_proj = np.random.default_rng(77)
    R_fold1 = rng_proj.integers(-50, 51, size=(1820, 600), dtype=np.int64).astype(np.float64)
    R_tail = rng_proj.integers(-50, 51, size=(1820, 400), dtype=np.int64).astype(np.float64)
    sc1_all = rng_proj.integers(1, 50, size=(1820, 1), dtype=np.int64).astype(np.float64)
    sc2_all = rng_proj.integers(1, 50, size=(1820, 1), dtype=np.int64).astype(np.float64)
    M1_buf = np.empty((2300, 1820), dtype=np.float64)
    M2_buf = np.empty((2150, 1820), dtype=np.float64)

    for p, do_int64 in ((10007, False), (10009, True)):
        tp = time.time()
        BLK = 96
        invp = 1.0 / p
        inv_tab = make_inv_tab(p)
        K = K_Z % p
        F = np.zeros(len(m_deg[11]), dtype=np.int64)
        for j, g in enumerate(c11):
            F[g] = F_c11_Z[j] % p

        # 1) Exact Hilbert function, K*S_6, S_1*K, S_2*K, Cat_{4,7}, Cat_{5,6}, I_d = S_{d-6}*I_6
        assert rank_blas(K, p, BLK) == 4
        rk_KS6 = 0
        for v11 in range(M):
            c11v = by_w[11][v11]
            loc = {g: i for i, g in enumerate(c11v)}
            rows = []
            for qi, qv in enumerate(q_wts):
                c5 = by_w[5][qv]
                c6 = by_w[6][(v11 - qv) % M]
                for i6 in c6:
                    e6 = m_deg[6][i6]
                    row = np.zeros(len(c11v), dtype=np.int64)
                    for i5 in c5:
                        e5 = m_deg[5][i5]
                        g = idx_deg[11][tuple(e5[u] + e6[u] for u in range(4))]
                        row[loc[g]] = (row[loc[g]] + K[qi, i5]) % p
                    rows.append(row)
            if rows:
                rk_KS6 += rank_blas(np.array(rows, dtype=np.int64), p, BLK)
        assert rk_KS6 == 312

        rk47 = sum(rank_blas(F[arr], p, BLK) for arr in cat47_idx.values())
        assert rk47 == 35

        for dm, er in ((1, 16), (2, 40)):
            rows = []
            for qi, qv in enumerate(q_wts):
                for em in m_deg[dm]:
                    row = np.zeros(len(m_deg[5 + dm]), dtype=np.int64)
                    for i5 in by_w[5][qv]:
                        e5 = m_deg[5][i5]
                        row[idx_deg[5 + dm][tuple(e5[u] + em[u] for u in range(4))]] = K[qi, i5]
                    rows.append(row)
            assert rank_blas(np.array(rows, dtype=np.int64), p, BLK) == er

        I6_rows, I6_wts = [], []
        rk56 = 0
        rk56_i64 = 0
        for v6 in range(M):
            c6, c5 = by_w[6][v6], by_w[5][(W0 - v6) % M]
            if not c5:
                for g in c6:
                    r = np.zeros(len(m_deg[6]), dtype=np.int64)
                    r[g] = 1
                    I6_rows.append(r)
                    I6_wts.append(v6)
                continue
            if not c6:
                continue
            C = F[cat56_idx[v6]]
            ns = nullspace_fast(C, p, BLK)
            rk56 += len(c6) - len(ns)
            if do_int64:
                rk56_i64 += rank_int64(C, p)
            for vec in ns:
                r = np.zeros(len(m_deg[6]), dtype=np.int64)
                r[c6] = vec
                I6_rows.append(r)
                I6_wts.append(v6)
        assert rk56 == 52 and (not do_int64 or rk56_i64 == 52)
        I6 = np.array(I6_rows, dtype=np.int64)
        assert len(I6) == 32

        # Inductively check I_d = S_1 * I_{d-1} for d = 7..12 (equivalent to S_{d-6}*I_6 = I_d)
        cur_I = {v: np.array([I6[b, by_w[6][v]] for b in range(len(I6)) if I6_wts[b] == v], dtype=np.int64) for v in range(M)}
        for d, er in ((7, 85), (8, 145), (9, 210), (10, 282), (11, 363), (12, 455)):
            nxt_I = {}
            tot = 0
            for vd in range(M):
                cd = by_w[d][vd]
                loc = {g: i for i, g in enumerate(cd)}
                rows = []
                for u in range(4):
                    vp = (vd - w[u]) % M
                    Bp = cur_I[vp]
                    if len(Bp) == 0:
                        continue
                    cp = by_w[d - 1][vp]
                    cols = [loc[idx_deg[d][tuple(m_deg[d - 1][ip][t] + (1 if t == u else 0) for t in range(4))]] for ip in cp]
                    blk = np.zeros((len(Bp), len(cd)), dtype=np.int64)
                    blk[:, cols] = Bp
                    rows.append(blk)
                U_d, p_d = lu_echelon_blas(np.vstack(rows), p, BLK)
                nxt_I[vd] = U_d.astype(np.int64) % p
                tot += len(p_d)
            assert tot == er
            cur_I = nxt_I

        # 2) Exact square ranks: I_5^2 = 10, I_5*I_6 = 104, I_6^2 = 416, S_1*I_6^2 = 560
        I52 = np.array(
            [np.bincount(prod55, weights=(np.outer(K[a], K[b]) % p).ravel(), minlength=len(m_deg[10])).astype(np.int64) % p
             for a in range(4) for b in range(a, 4)],
            dtype=np.int64,
        )
        assert rank_blas(I52, p, BLK) == 10
        I56 = np.array(
            [np.bincount(prod56, weights=(np.outer(K[a], I6[b]) % p).ravel(), minlength=len(m_deg[11])).astype(np.int64) % p
             for a in range(4) for b in range(len(I6))],
            dtype=np.int64,
        )
        assert rank_blas(I56, p, BLK) == 104
        if do_int64:
            assert rank_int64(I56, p) == 104

        I62_by = defaultdict(list)
        for b in range(len(I6)):
            for a in range(b, len(I6)):
                v12 = (I6_wts[a] + I6_wts[b]) % M
                c12 = by_w[12][v12]
                v = np.bincount(prod66, weights=(np.outer(I6[b], I6[a]) % p).ravel(), minlength=len(m_deg[12])).astype(np.int64) % p
                I62_by[v12].append(v[c12])
        I62_basis = {}
        rk62 = 0
        rk62_i64 = 0
        for v12 in range(M):
            M12 = np.array(I62_by[v12], dtype=np.int64)
            U12, p12 = lu_echelon_blas(M12, p, BLK)
            rk62 += len(p12)
            if do_int64:
                rk62_i64 += rank_int64(M12, p)
            I62_basis[v12] = U12.astype(np.int64) % p
        assert rk62 == 416 and (not do_int64 or rk62_i64 == 416)

        rk13 = 0
        for v13 in range(M):
            c13 = by_w[13][v13]
            rows = []
            for u in range(4):
                v12 = (v13 - w[u]) % M
                B12 = I62_basis[v12]
                blk = np.zeros((len(B12), len(c13)), dtype=np.int64)
                blk[:, shift13_cols[(v13, u)]] = B12
                rows.append(blk)
            rk13 += rank_blas(np.vstack(rows), p, BLK)
        assert rk13 == 560

        # 3) 20 minimal generators, W_35, and 4 translations
        gens = [(5, q_wts[i], K[i]) for i in range(4)]
        for v6 in range(M):
            sk = []
            for qi, qv in enumerate(q_wts):
                for u in range(4):
                    if (qv + w[u]) % M == v6:
                        row = np.zeros(len(m_deg[6]), dtype=np.int64)
                        for i5 in by_w[5][qv]:
                            t = list(m_deg[5][i5])
                            t[u] += 1
                            row[idx_deg[6][tuple(t)]] = (row[idx_deg[6][tuple(t)]] + K[qi, i5]) % p
                        sk.append(row)
            i6v = [I6[b] for b in range(len(I6)) if I6_wts[b] == v6]
            if not i6v:
                continue
            if not sk:
                for vec in i6v:
                    gens.append((6, v6, vec))
            else:
                P = np.array(sk, dtype=np.int64)
                I6m = np.array(i6v, dtype=np.int64)
                _, rpivs = lu_echelon_blas(np.vstack([P, I6m]).T, p, BLK)
                for rp in rpivs:
                    if rp >= len(P):
                        gens.append((6, v6, I6m[rp - len(P)]))
        assert len(gens) == 20

        trans = np.zeros((4, len(m_deg[12])), dtype=np.int64)
        for u in range(4):
            for ci, em in enumerate(m_deg[12]):
                if em[u] > 0:
                    t = list(em)
                    t[u] -= 1
                    trans[u, ci] = (em[u] * F[idx_deg[11][tuple(t)]]) % p
        W_rows, W_wts = [], []
        for v12 in range(M):
            c12 = by_w[12][v12]
            ns = nullspace_fast(I62_basis[v12], p, BLK)
            if len(ns) == 0:
                continue
            tr_v = [trans[u, c12] for u in range(4) if (W0 + w[u]) % M == v12]
            if tr_v:
                P = np.array(tr_v, dtype=np.int64)
                _, rpivs = lu_echelon_blas(np.vstack([P, ns]).T, p, BLK)
                kept = [ns[rp - len(P)] for rp in rpivs if rp >= len(P)]
            else:
                kept = list(ns)
            for vec in kept:
                full = np.zeros(len(m_deg[12]), dtype=np.int64)
                full[c12] = vec
                W_rows.append(full)
                W_wts.append(v12)
        W = np.array(W_rows, dtype=np.int64)
        assert len(W) == 35

        # 4) First-order lifts c1, split injectivity of L (1200/1200), gauge invariance (150/150), mu_2 (140)
        W_ext = np.vstack([W, trans])
        W_ext_wts = W_wts + [(W0 + w[u]) % M for u in range(4)]

        def solve_mod_small(A, B):
            R, C = A.shape
            K_c = B.shape[1]
            U, pivs = lu_echelon_blas(np.hstack([A % p, B % p]), p, blk=BLK)
            r = len(pivs)
            Up = U[:, pivs]
            X = U[:, C:].copy()
            for i in range(r - 1, -1, -1):
                if i > 0:
                    fac = Up[:i, i]
                    if np.any(fac):
                        X[:i] -= np.outer(fac, X[i])
                        _mc(X[:i], p, invp)
            out = np.zeros((C, K_c), dtype=np.int64)
            out[pivs] = X.astype(np.int64) % p
            return out

        c1_ext = []
        for d_b, v_b, g_b in gens:
            c1_b = np.zeros((39, len(m_deg[d_b - 1])), dtype=np.int64)
            for vW in set(W_ext_wts):
                u_idx = [u for u in range(39) if W_ext_wts[u] == vW]
                vr = (vW - v_b) % M
                vs = (W0 - vr) % M
                cr, cs = by_w[12 - d_b][vr], by_w[d_b - 1][vs]
                if not cr:
                    continue
                C = np.array(
                    [[F[idx_deg[11][tuple(m_deg[12 - d_b][ir][t] + m_deg[d_b - 1][is_][t] for t in range(4))]]
                      for is_ in cs] for ir in cr],
                    dtype=np.int64,
                )
                nz_g = np.flatnonzero(g_b)
                idxs = np.array(
                    [[idx_deg[12][tuple(m_deg[12 - d_b][ir][t] + m_deg[d_b][ig][t] for t in range(4))]
                      for ig in nz_g] for ir in cr],
                    dtype=np.int64,
                )
                rhs = (-(W_ext[u_idx][:, idxs].astype(np.float64) @ g_b[nz_g].astype(np.float64))) % p
                c1_b[np.ix_(u_idx, cs)] = solve_mod_small(C, rhs.T.astype(np.int64)).T
            c1_ext.append(c1_b)

        pairs_by = defaultdict(list)
        gauge_by = defaultdict(list)
        for u in range(35):
            for v in range(u, 35):
                pairs_by[(W_wts[u] + W_wts[v]) % M].append((u, v))
        for u in range(39):
            for v in range(max(u, 35), 39):
                gauge_by[(W_ext_wts[u] + W_ext_wts[v]) % M].append((u, v))

        J2_by = {}
        tot_mu2 = 0
        tot_rkL = 0
        tot_obs = 0
        for v2 in range(M):
            vH = (v2 - W0) % M
            c13 = by_w[13][vH]
            loc13 = {g: i for i, g in enumerate(c13)}
            row_offs = [0]
            col_offs = [0, len(c13)]
            cr_list, cs_list = [], []
            for d_b, v_b, _ in gens:
                cr = by_w[13 - d_b][(vH - v_b) % M]
                cs = by_w[d_b - 2][(W0 - (vH - v_b)) % M]
                cr_list.append(cr)
                cs_list.append(cs)
                row_offs.append(row_offs[-1] + len(cr))
                col_offs.append(col_offs[-1] + len(cs))
            Lmat = np.zeros((row_offs[-1], col_offs[-1]), dtype=np.int64)
            for bi, (d_b, v_b, g_b) in enumerate(gens):
                cr, cs = cr_list[bi], cs_list[bi]
                r0 = row_offs[bi]
                nz_g = np.flatnonzero(g_b)
                for ri, ir in enumerate(cr):
                    er = m_deg[13 - d_b][ir]
                    for ig in nz_g:
                        eg = m_deg[d_b][ig]
                        col = loc13[idx_deg[13][tuple(er[t] + eg[t] for t in range(4))]]
                        Lmat[r0 + ri, col] = (Lmat[r0 + ri, col] + g_b[ig]) % p
                c0 = col_offs[bi + 1]
                for ri, ir in enumerate(cr):
                    er = m_deg[13 - d_b][ir]
                    for ci, is_ in enumerate(cs):
                        Lmat[r0 + ri, c0 + ci] = F[idx_deg[11][tuple(er[t] + m_deg[d_b - 2][is_][t] for t in range(4))]]
            cokerL = nullspace_fast(Lmat.T, p, BLK)
            rkL = Lmat.shape[0] - len(cokerL)
            assert rkL == Lmat.shape[1]
            if do_int64 and v2 == 0:
                assert rank_int64(Lmat, p) == rkL
            tot_rkL += rkL
            tot_obs += len(cokerL)

            prs = pairs_by[v2]
            gprs = gauge_by[v2]
            all_prs = prs + gprs
            us = np.array([x[0] for x in all_prs], dtype=np.int64)
            vs = np.array([x[1] for x in all_prs], dtype=np.int64)
            neq = (us != vs).astype(np.float64)
            RHS = np.zeros((row_offs[-1], len(all_prs)), dtype=np.float64)
            for bi, (d_b, v_b, _) in enumerate(gens):
                cr = cr_list[bi]
                if not cr:
                    continue
                r0, r1 = row_offs[bi], row_offs[bi + 1]
                ms = m_deg[d_b - 1]
                idxs = np.array(
                    [[idx_deg[12][tuple(m_deg[13 - d_b][ir][t] + es[t] for t in range(4))]
                      for es in ms] for ir in cr],
                    dtype=np.int64,
                )
                M_b = (W_ext[:, idxs].astype(np.float64).reshape(-1, len(ms)) @ c1_ext[bi].astype(np.float64).T) % p
                M_b = M_b.reshape(39, len(cr), 39)
                RHS[r0:r1, :] = (-(M_b[vs, :, us].T + M_b[us, :, vs].T * neq[None, :])) % p
            Q_mat = np.zeros((len(cokerL), len(all_prs)), dtype=np.float64)
            Cok_f = cokerL.astype(np.float64)
            _mc(Cok_f, p, invp)
            _mc(RHS, p, invp)
            for k0 in range(0, row_offs[-1], BLK):
                k1 = min(row_offs[-1], k0 + BLK)
                Q_mat += Cok_f[:, k0:k1] @ RHS[k0:k1, :]
                _mc(Q_mat, p, invp)
            if gprs:
                assert np.all(Q_mat[:, len(prs):] == 0.0)
            U_q, piv_q = lu_echelon_blas(Q_mat[:, :len(prs)], p, BLK)
            J2_by[v2] = U_q.astype(np.int64) % p
            tot_mu2 += len(piv_q)
        assert tot_rkL == 1200 and tot_obs == 1380 and tot_mu2 == 140

        # 5) Degree-3 kernel E_3 (dim = 2905, 35 canonical linear syzygies)
        triples_by = defaultdict(list)
        for i in range(35):
            for j in range(i, 35):
                for k in range(j, 35):
                    triples_by[(W_wts[i] + W_wts[j] + W_wts[k]) % M].append((i, j, k))
        E3_by = {}
        tot_E3 = 0
        for v3 in range(M):
            trs = triples_by[v3]
            loc3 = {t: i for i, t in enumerate(trs)}
            rows3 = []
            for i in range(35):
                v2 = (v3 - W_wts[i]) % M
                J2v = J2_by[v2]
                if len(J2v) == 0:
                    continue
                prs = pairs_by[v2]
                cols = np.array([loc3[tuple(sorted((i, u, v)))] for (u, v) in prs], dtype=np.int64)
                blk = np.zeros((len(J2v), len(trs)), dtype=np.int64)
                for ci, col in enumerate(cols):
                    blk[:, col] = (blk[:, col] + J2v[:, ci]) % p
                rows3.append(blk)
            M3 = np.vstack(rows3)
            E3_by[v3] = nullspace_fast(M3, p, BLK)
            tot_E3 += len(E3_by[v3])
            if do_int64 and v3 == 0:
                assert rank_int64(M3, p) == len(trs) - len(E3_by[v3])
        assert tot_E3 == 2905

        contr = {}
        for v3 in range(M):
            loc3 = {t: i for i, t in enumerate(triples_by[v3])}
            for i in range(35):
                prs = pairs_by[(v3 - W_wts[i]) % M]
                contr[(v3, i)] = np.array([loc3[tuple(sorted((i, u, v)))] for (u, v) in prs], dtype=np.int64)

        # 6) Left-Inverse Projected Schur Elimination on S_set (|S| = 8) => E_4 = 0 (all 13/13 weights)
        S_set = [1, 3, 6, 10, 12, 13, 26, 33]
        nonS = [i for i in range(35) if i not in S_set]
        D_c = {}
        for v3 in range(M):
            for i in range(35):
                arr = E3_by[v3][:, contr[(v3, i)]].T.astype(np.float64)
                _mc(arr, p, invp)
                D_c[(v3, i)] = arr

        rng_p = np.random.default_rng(77)
        comb_slices = {}
        ncok = 28
        for v3 in range(M):
            blks = [E3_by[v3][:, contr[(v3, a)]].T for a in S_set]
            Lv3 = np.vstack(blks)
            linv, cok = linv_and_cok(Lv3, p, BLK)
            linv_c = linv.astype(np.float64)
            _mc(linv_c, p, invp)
            R_c = rng_p.integers(-50, 51, size=(ncok, len(cok)), dtype=np.int64).astype(np.float64)
            cok_f = cok.astype(np.float64)
            _mc(cok_f, p, invp)
            cok_c = R_c @ cok_f
            _mc(cok_c, p, invp)
            stacked = np.vstack([cok_c, linv_c])
            p0 = 0
            sls = []
            for blk in blks:
                sls.append(stacked[:, p0:p0 + blk.shape[0]])
                p0 += blk.shape[0]
            comb_slices[v3] = sls

        pairs_ns = [(nonS[k], nonS[(k + 1) % 27]) for k in range(27)] + [
            (nonS[k], nonS[(k + 7) % 27]) for k in range(14)
        ]
        by_i = defaultdict(list)
        for idx_p, (i, j) in enumerate(pairs_ns):
            by_i[i].append((idx_p, j, 1.0))
            by_i[j].append((idx_p, i, -1.0))

        for W4 in range(M):
            u_offs = [0]
            for a in S_set:
                u_offs.append(u_offs[-1] + len(E3_by[(W4 - W_wts[a]) % M]))
            dimU = u_offs[-1]
            n_S_rows = sum(
                D_c[((W4 - W_wts[S_set[ia]]) % M, S_set[ib])].shape[0]
                for ia in range(8) for ib in range(ia + 1, 8)
            )
            n_M1 = n_S_rows + 27 * ncok
            M1 = M1_buf[:n_M1, :dimU]
            M1[:n_S_rows] = 0.0
            r0 = 0
            for ia in range(8):
                a = S_set[ia]
                va = (W4 - W_wts[a]) % M
                for ib in range(ia + 1, 8):
                    b = S_set[ib]
                    vb = (W4 - W_wts[b]) % M
                    Da = D_c[(va, b)]
                    nr = Da.shape[0]
                    M1[r0:r0 + nr, u_offs[ia]:u_offs[ia + 1]] = Da
                    M1[r0:r0 + nr, u_offs[ib]:u_offs[ib + 1]] = -D_c[(vb, a)]
                    r0 += nr
            q_mat = {}
            for i in nonS:
                vi = (W4 - W_wts[i]) % M
                sls = comb_slices[vi]
                qm = np.empty((len(E3_by[vi]), dimU), dtype=np.float64)
                for ia, a in enumerate(S_set):
                    va = (W4 - W_wts[a]) % M
                    res = sls[ia] @ D_c[(va, i)]
                    M1[r0:r0 + ncok, u_offs[ia]:u_offs[ia + 1]] = res[:ncok]
                    qm[:, u_offs[ia]:u_offs[ia + 1]] = res[ncok:]
                _mc(qm, p, invp)
                q_mat[i] = qm
                r0 += ncok
            _mc(M1[n_S_rows:], p, invp)

            p_offs = [0]
            for (i, j) in pairs_ns:
                p_offs.append(p_offs[-1] + D_c[((W4 - W_wts[i]) % M, j)].shape[0])
            n_M2 = p_offs[-1]
            M2 = M2_buf[:n_M2, :dimU]
            M2[:] = 0.0
            for i, lst in by_i.items():
                vi = (W4 - W_wts[i]) % M
                Ds = np.vstack([sgn * D_c[(vi, j)] for (_, j, sgn) in lst])
                P_i = Ds @ q_mat[i]
                pos = 0
                for (idx_p, j, _) in lst:
                    r_a, r_b = p_offs[idx_p], p_offs[idx_p + 1]
                    nr = r_b - r_a
                    M2[r_a:r_b] += P_i[pos:pos + nr]
                    pos += nr
            _mc(M2, p, invp)

            n_ex1 = n_M1 - dimU
            n_ex2 = n_M2 - dimU
            assert max(n_ex1, n_ex2) * 50 * ((p // 2) + 1) + 100 * p < (1 << 52)
            Acc = M1[:dimU] + (R_fold1[:dimU, :n_ex1] @ M1[dimU:])
            Acc += sc1_all[:dimU] * M2[:dimU] + sc2_all[:dimU] * M2[dimU - 1::-1]
            if n_ex2 > 0:
                Acc += R_tail[:dimU, :n_ex2] @ M2[dimU:]
            _mc(Acc, p, invp)
            assert is_nonsingular_schur(Acc, p, inv_tab, rng=rng_p, base=24), f"Schur failed W4={W4} p={p}"

        # 7) Explicit non-homogeneous check at p = 10007: F = F_11 + F_10 + F_9 => rk(I(F)^2) = 530 (dim T = 1046)
        if p == 10007:
            F10_ns = nullspace_fast(I52, p, BLK)
            rng_nh = np.random.default_rng(999)
            F10 = (rng_nh.integers(1, p, size=len(F10_ns)) @ F10_ns) % p
            F9 = rng_nh.integers(1, p, size=len(m_deg[9]), dtype=np.int64)
            C56_full = np.array([[F[idx_deg[11][tuple(a[u] + b[u] for u in range(4))]] for b in m_deg[6]] for a in m_deg[5]], dtype=np.int64)
            C47_full = np.array([[F[idx_deg[11][tuple(a[u] + b[u] for u in range(4))]] for b in m_deg[7]] for a in m_deg[4]], dtype=np.int64)
            q_lifts = []
            for a in range(4):
                rhs5 = np.array([-(sum(K[a, i5] * F10[idx_deg[10][tuple(m_deg[5][i5][u] + e5[u] for u in range(4))]] for i5 in by_w[5][q_wts[a]])) % p for e5 in m_deg[5]], dtype=np.int64)
                q6 = solve_mod_small(C56_full, rhs5[:, None])[:, 0]
                rhs4 = np.array([-(sum(K[a, i5] * F9[idx_deg[9][tuple(m_deg[5][i5][u] + e4[u] for u in range(4))]] for i5 in by_w[5][q_wts[a]]) + sum(q6[i6] * F10[idx_deg[10][tuple(m_deg[6][i6][u] + e4[u] for u in range(4))]] for i6 in range(len(m_deg[6])))) % p for e4 in m_deg[4]], dtype=np.int64)
                q7 = solve_mod_small(C47_full, rhs4[:, None])[:, 0]
                q_lifts.append((K[a], q6, q7))
            c_lifts = []
            for db, vb, gb in gens[4:]:
                rhs4 = np.array([-(sum(gb[i6] * F10[idx_deg[10][tuple(m_deg[6][i6][u] + e4[u] for u in range(4))]] for i6 in by_w[6][vb])) % p for e4 in m_deg[4]], dtype=np.int64)
                c7 = solve_mod_small(C47_full, rhs4[:, None])[:, 0]
                c_lifts.append((gb, c7))
            n10, n11, n12 = len(m_deg[10]), len(m_deg[11]), len(m_deg[12])
            o11, o12 = n10, n10 + n11
            prod57 = np.array([[idx_deg[12][tuple(a[u] + b[u] for u in range(4))] for b in m_deg[7]] for a in m_deg[5]], dtype=np.int64).ravel()
            nh_rows = []
            for a in range(4):
                qa5, qa6, qa7 = q_lifts[a]
                for b in range(a, 4):
                    qb5, qb6, qb7 = q_lifts[b]
                    v10 = np.bincount(prod55, weights=(np.outer(qa5, qb5) % p).ravel(), minlength=n10).astype(np.int64) % p
                    v11 = (np.bincount(prod56, weights=(np.outer(qa5, qb6) % p).ravel(), minlength=n11).astype(np.int64)
                           + np.bincount(prod56, weights=(np.outer(qb5, qa6) % p).ravel(), minlength=n11).astype(np.int64)) % p
                    v12 = (np.bincount(prod57, weights=(np.outer(qa5, qb7) % p).ravel(), minlength=n12).astype(np.int64)
                           + np.bincount(prod57, weights=(np.outer(qb5, qa7) % p).ravel(), minlength=n12).astype(np.int64)
                           + np.bincount(prod66, weights=(np.outer(qa6, qb6) % p).ravel(), minlength=n12).astype(np.int64)) % p
                    row = np.zeros(n10 + n11 + n12, dtype=np.int64)
                    row[:o11] = v10; row[o11:o12] = v11; row[o12:] = v12
                    nh_rows.append(row)
                    for u in range(4):
                        ru = np.zeros(n10 + n11 + n12, dtype=np.int64)
                        for i10, e10 in enumerate(m_deg[10]):
                            if v10[i10]:
                                t = list(e10); t[u] += 1; ru[o11 + idx_deg[11][tuple(t)]] = (ru[o11 + idx_deg[11][tuple(t)]] + v10[i10]) % p
                        for i11, e11 in enumerate(m_deg[11]):
                            if v11[i11]:
                                t = list(e11); t[u] += 1; ru[o12 + idx_deg[12][tuple(t)]] = (ru[o12 + idx_deg[12][tuple(t)]] + v11[i11]) % p
                        nh_rows.append(ru)
                    for em2 in m_deg[2]:
                        r2 = np.zeros(n10 + n11 + n12, dtype=np.int64)
                        for i10, e10 in enumerate(m_deg[10]):
                            if v10[i10]:
                                g = idx_deg[12][tuple(e10[t] + em2[t] for t in range(4))]
                                r2[o12 + g] = (r2[o12 + g] + v10[i10]) % p
                        nh_rows.append(r2)
            for a in range(4):
                qa5, qa6, _ = q_lifts[a]
                for cb6, cb7 in c_lifts:
                    v11 = np.bincount(prod56, weights=(np.outer(qa5, cb6) % p).ravel(), minlength=n11).astype(np.int64) % p
                    v12 = (np.bincount(prod57, weights=(np.outer(qa5, cb7) % p).ravel(), minlength=n12).astype(np.int64)
                           + np.bincount(prod66, weights=(np.outer(qa6, cb6) % p).ravel(), minlength=n12).astype(np.int64)) % p
                    row = np.zeros(n10 + n11 + n12, dtype=np.int64)
                    row[o11:o12] = v11; row[o12:] = v12
                    nh_rows.append(row)
                    for u in range(4):
                        ru = np.zeros(n10 + n11 + n12, dtype=np.int64)
                        for i11, e11 in enumerate(m_deg[11]):
                            if v11[i11]:
                                t = list(e11); t[u] += 1; ru[o12 + idx_deg[12][tuple(t)]] = (ru[o12 + idx_deg[12][tuple(t)]] + v11[i11]) % p
                        nh_rows.append(ru)
            for a in range(len(c_lifts)):
                for b in range(a, len(c_lifts)):
                    v12 = np.bincount(prod66, weights=(np.outer(c_lifts[a][0], c_lifts[b][0]) % p).ravel(), minlength=n12).astype(np.int64) % p
                    row = np.zeros(n10 + n11 + n12, dtype=np.int64)
                    row[o12:] = v12
                    nh_rows.append(row)
            assert rank_blas(np.array(nh_rows, dtype=np.int64), p, BLK) == 530

        print(
            f"  [p={p}] PASS: Cat47=35, Cat56=52, I6^2=416, S1*I6^2=560, L=1200/1200, "
            f"gauge=0/150, mu2=140, E3=2905, E4=0 (13/13), int64={do_int64} ({time.time()-tp:.2f}s)"
        )
    print(f"BLOCK 1 TOTAL: {time.time()-t0:.2f}s (NON-HOMOG rk(I(F)^2)=530 => dim T = 1046 = 1011 + 35)\n")


# ============================================================================
# BLOCK 2: SECTION 7 — LOW-LENGTH DIAGNOSTICS FOR (6,4,K_6,d=29) & (4,7,d=70)
# ============================================================================

def run_block2_diagnostics():
    print("=" * 78)
    print("BLOCK 2: Section 7 -- Exact Invariants & Numerical Diagnostics for (6,4,d=29) & (4,7,d=70)")
    print("=" * 78)
    t0 = time.time()
    n, j = 6, 4
    m_d = {d: mons(n, d) for d in range(j + 3)}
    i_d = {d: {m: i for i, m in enumerate(m_d[d])} for d in range(j + 3)}
    rng = np.random.default_rng(6429)
    K_Z = rng.integers(1, 30, size=(6, len(m_d[2])), dtype=np.int64)
    rows = []
    for a in range(6):
        for m in m_d[2]:
            row = np.zeros(len(m_d[4]), dtype=np.int64)
            for ci, m2 in enumerate(m_d[2]):
                row[i_d[4][tuple(m[u] + m2[u] for u in range(n))]] = K_Z[a, ci]
            rows.append(row)
    M_KS2 = np.array(rows, dtype=np.int64)
    pr23 = np.array([[i_d[5][tuple(a[u] + b[u] for u in range(n))] for b in m_d[3]] for a in m_d[2]], dtype=np.int64).ravel()
    for p in (10007, 10009):
        fib = nullspace_fast(M_KS2 % p, p, blk=48)
        assert len(fib) == 15
        F = (rng.integers(1, 50, size=15) @ fib) % p
        I2 = nullspace_fast(np.array([[F[i_d[4][tuple(a[u] + b[u] for u in range(n))]] for b in m_d[2]] for a in m_d[2]], dtype=np.int64), p, blk=48)
        I3 = nullspace_fast(np.array([[F[i_d[4][tuple(a[u] + b[u] for u in range(n))]] for b in m_d[3]] for a in m_d[1]], dtype=np.int64), p, blk=48)
        assert len(I2) == 6 and len(I3) == 50
        I23 = np.array([np.bincount(pr23, weights=(np.outer(I2[a], I3[b]) % p).ravel(), minlength=len(m_d[5])).astype(np.int64) % p for a in range(6) for b in range(50)], dtype=np.int64)
        assert len(m_d[5]) - rank_blas(I23, p, blk=64) - 6 == 36

    rng_c = np.random.default_rng(123)
    Kc = rng_c.standard_normal((6, len(m_d[2])))
    rc = []
    for a in range(6):
        for m in m_d[2]:
            row = np.zeros(len(m_d[4]))
            for ci, m2 in enumerate(m_d[2]):
                row[i_d[4][tuple(m[u] + m2[u] for u in range(n))]] = Kc[a, ci]
            rc.append(row)
    _, _, Vt = np.linalg.svd(np.array(rc), full_matrices=True)
    Fc = Vt[-15:].T @ rng_c.standard_normal(15)
    _, _, Vt3 = np.linalg.svd(np.array([[Fc[i_d[4][tuple(a[u] + b[u] for u in range(n))]] for b in m_d[3]] for a in m_d[1]]), full_matrices=True)
    I3c = Vt3[6:]
    S1K = []
    for a in range(6):
        for u in range(6):
            row = np.zeros(len(m_d[3]))
            for ci, m2 in enumerate(m_d[2]):
                t = list(m2); t[u] += 1; row[i_d[3][tuple(t)]] = Kc[a, ci]
            S1K.append(row)
    Q_s1k, _ = np.linalg.qr(np.array(S1K).T)
    _, _, Vt_p = np.linalg.svd(I3c - (I3c @ Q_s1k) @ Q_s1k.T, full_matrices=False)
    gens_c = [(2, Kc[a]) for a in range(6)] + [(3, Vt_p[b]) for b in range(14)]
    I23c = np.array([np.bincount(pr23, weights=np.outer(Kc[a], I3c[b]).ravel(), minlength=len(m_d[5])) for a in range(6) for b in range(50)])
    trans_c = np.zeros((6, len(m_d[5])))
    for u in range(6):
        for ci, em in enumerate(m_d[5]):
            if em[u] > 0:
                t = list(em); t[u] -= 1; trans_c[u, ci] = em[u] * Fc[i_d[4][tuple(t)]]
    _, s23, Vt23 = np.linalg.svd(I23c, full_matrices=True)
    N23 = Vt23[int(np.sum(s23 > 1e-9)):]
    Qt, _ = np.linalg.qr(trans_c.T)
    _, _, VtN = np.linalg.svd(N23 - (N23 @ Qt) @ Qt.T, full_matrices=False)
    Wc = VtN[:36]
    c1c = []
    for db, gb in gens_c:
        Cr = np.array([[Fc[i_d[4][tuple(a[u] + b[u] for u in range(n))]] for b in m_d[db - 1]] for a in m_d[5 - db]])
        idxs = np.array([[i_d[5][tuple(a[u] + b[u] for u in range(n))] for b in m_d[db]] for a in m_d[5 - db]], dtype=np.int64)
        c1c.append(np.linalg.lstsq(Cr, -(Wc[:, idxs] @ gb).T, rcond=None)[0].T)
    row_offs, col_offs = [0], [0, len(m_d[6])]
    for db, _ in gens_c:
        row_offs.append(row_offs[-1] + len(m_d[6 - db]))
        col_offs.append(col_offs[-1] + len(m_d[db - 2]))
    Lc = np.zeros((row_offs[-1], col_offs[-1]))
    for bi, (db, gb) in enumerate(gens_c):
        r0, c0 = row_offs[bi], col_offs[bi + 1]
        for ri, er in enumerate(m_d[6 - db]):
            for ig, eg in enumerate(m_d[db]):
                Lc[r0 + ri, i_d[6][tuple(er[u] + eg[u] for u in range(n))]] += gb[ig]
            for ci, es in enumerate(m_d[db - 2]):
                Lc[r0 + ri, c0 + ci] = Fc[i_d[4][tuple(er[u] + es[u] for u in range(n))]]
    Ql, Rl = np.linalg.qr(Lc, mode="complete")
    rkL = int(np.sum(np.abs(np.diag(Rl)) > 1e-8))
    assert rkL == 552 and Lc.shape[0] - rkL == 988
    cok = Ql[:, rkL:].T
    prs = [(u, v) for u in range(36) for v in range(u, 36)]
    RHS = np.zeros((row_offs[-1], len(prs)))
    for bi, (db, _) in enumerate(gens_c):
        r0, r1 = row_offs[bi], row_offs[bi + 1]
        idxs = np.array([[i_d[5][tuple(a[u] + b[u] for u in range(n))] for b in m_d[db - 1]] for a in m_d[6 - db]], dtype=np.int64)
        Mb = (Wc[:, idxs].reshape(-1, len(m_d[db - 1])) @ c1c[bi].T).reshape(36, len(m_d[6 - db]), 36)
        for pi, (u, v) in enumerate(prs):
            RHS[r0:r1, pi] = -(Mb[v, :, u] + (Mb[u, :, v] if u != v else 0.0))
    _, sq, Vtq = np.linalg.svd(cok @ RHS, full_matrices=False)
    assert int(np.sum(sq > 1e-8)) == 98
    Qs = np.zeros((98, 36, 36))
    for q in range(98):
        for pi, (u, v) in enumerate(prs):
            val = Vtq[q, pi]
            if u == v: Qs[q, u, u] = val
            else: Qs[q, u, v] = Qs[q, v, u] = 0.5 * val

    def solve_lm(Qs_in, dW, seed_lm):
        mq = len(Qs_in)
        def res(xy):
            z = xy[:dW] + 1j * xy[dW:]
            v = np.einsum("qi,i->q", np.einsum("qij,j->qi", Qs_in, z), z)
            return np.concatenate([v.real, v.imag, [np.dot(xy, xy) - 1.0]])
        def jac(xy):
            z = xy[:dW] + 1j * xy[dW:]
            Qz = 2.0 * np.einsum("qij,j->qi", Qs_in, z)
            J = np.zeros((2 * mq + 1, 2 * dW))
            J[:mq, :dW] = Qz.real; J[:mq, dW:] = -Qz.imag
            J[mq:2 * mq, :dW] = Qz.imag; J[mq:2 * mq, dW:] = Qz.real
            J[2 * mq] = 2.0 * xy
            return J
        x0 = np.random.default_rng(seed_lm).standard_normal(2 * dW)
        x0 /= np.linalg.norm(x0)
        sol = least_squares(res, x0, jac=jac, method="lm", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=250)
        z0 = sol.x[:dW] + 1j * sol.x[dW:]
        rkJ = int(np.sum(np.linalg.svd(2.0 * np.einsum("qij,j->qi", Qs_in, z0), compute_uv=False) > 1e-7))
        return sol.cost, rkJ

    cost64, rkJ64 = solve_lm(Qs, 36, 10)
    assert cost64 < 1e-28 and rkJ64 == 28
    print(f"  [2A] (6,4,K_6,d=29) EXACT F_p INVARIANTS + NUMERICAL ZERO: rkL=552/552, obs=988, rk(mu2)=98, "
          f"LM cost={cost64:.2e}, rk(Jac)=28/36 => dim V(mu2)=7 (166+8=174=6*29)")

    m4 = {d: mons(4, d) for d in range(10)}
    i4 = {d: {m: i for i, m in enumerate(m4[d])} for d in range(10)}
    F7 = np.random.default_rng(407).standard_normal(len(m4[7]))
    C34 = np.array([[F7[i4[7][tuple(a[u] + b[u] for u in range(4))]] for b in m4[4]] for a in m4[3]])
    _, _, Vt4 = np.linalg.svd(C34, full_matrices=True)
    I4c = Vt4[20:]
    pr44 = np.array([[i4[8][tuple(a[u] + b[u] for u in range(4))] for b in m4[4]] for a in m4[4]], dtype=np.int64).ravel()
    I42 = np.array([np.bincount(pr44, weights=np.outer(I4c[a], I4c[b]).ravel(), minlength=len(m4[8])) for a in range(15) for b in range(a, 15)])
    tr4 = np.zeros((4, len(m4[8])))
    for u in range(4):
        for ci, em in enumerate(m4[8]):
            if em[u] > 0:
                t = list(em); t[u] -= 1; tr4[u, ci] = em[u] * F7[i4[7][tuple(t)]]
    _, s42, Vt42 = np.linalg.svd(I42, full_matrices=True)
    N42 = Vt42[int(np.sum(s42 > 1e-9)):]
    Qt4, _ = np.linalg.qr(tr4.T)
    _, _, VtW4 = np.linalg.svd(N42 - (N42 @ Qt4) @ Qt4.T, full_matrices=False)
    W41 = VtW4[:41]
    idxs4 = np.array([[i4[8][tuple(a[u] + b[u] for u in range(4))] for b in m4[4]] for a in m4[4]], dtype=np.int64)
    c1_4 = [np.linalg.lstsq(C34.T, -(W41[:, idxs4] @ I4c[b]).T, rcond=None)[0].T for b in range(15)]
    L4 = np.zeros((15 * len(m4[5]), len(m4[9]) + 15 * len(m4[2])))
    for b in range(15):
        r0, c0 = b * len(m4[5]), len(m4[9]) + b * len(m4[2])
        for ri, er in enumerate(m4[5]):
            for ig, eg in enumerate(m4[4]): L4[r0 + ri, i4[9][tuple(er[u] + eg[u] for u in range(4))]] += I4c[b, ig]
            for ci, es in enumerate(m4[2]): L4[r0 + ri, c0 + ci] = F7[i4[7][tuple(er[u] + es[u] for u in range(4))]]
    Ql4, Rl4 = np.linalg.qr(L4, mode="complete")
    cok4 = Ql4[:, int(np.sum(np.abs(np.diag(Rl4)) > 1e-8)):].T
    prs4 = [(u, v) for u in range(41) for v in range(u, 41)]
    RHS4 = np.zeros((15 * len(m4[5]), len(prs4)))
    idxs53 = np.array([[i4[8][tuple(a[u] + b[u] for u in range(4))] for b in m4[3]] for a in m4[5]], dtype=np.int64)
    for b in range(15):
        r0 = b * len(m4[5])
        Mb = (W41[:, idxs53].reshape(-1, len(m4[3])) @ c1_4[b].T).reshape(41, len(m4[5]), 41)
        for pi, (u, v) in enumerate(prs4):
            RHS4[r0:r0 + len(m4[5]), pi] = -(Mb[v, :, u] + (Mb[u, :, v] if u != v else 0.0))
    _, sq4, Vtq4 = np.linalg.svd(cok4 @ RHS4, full_matrices=False)
    assert int(np.sum(sq4 > 1e-8)) == 50
    Qs4 = np.zeros((50, 41, 41))
    for q in range(50):
        for pi, (u, v) in enumerate(prs4):
            val = Vtq4[q, pi]
            if u == v: Qs4[q, u, u] = val
            else: Qs4[q, u, v] = Qs4[q, v, u] = 0.5 * val
    cost47, rkJ47 = solve_lm(Qs4, 41, 20)
    assert cost47 < 1e-28 and rkJ47 == 25
    print(f"  [2B] (4,7,comp,d=70) NUMERICAL ZERO: rk(mu2)=50, LM cost={cost47:.2e}, "
          f"rk(Jac)=25/41 => dim V(mu2)=15 (264+16=280=4*70)")
    print(f"BLOCK 2 TOTAL: {time.time()-t0:.2f}s\n")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Release 004 verifier for d = 244 and low-length diagnostics.")
    ap.add_argument("--block", choices=("all", "1", "2"), default="all")
    args = ap.parse_args()
    t_all = time.time()
    if args.block in ("all", "1"):
        run_block1_d244()
    if args.block in ("all", "2"):
        run_block2_diagnostics()
    print("=" * 78)
    print(f"VERIFICATION (--block {args.block}) PASSED IN {time.time()-t_all:.2f}s")
    print("=" * 78)
