#!/usr/bin/env python3
"""
Bit-Exact Dual-Prime Verification Suite for Information Composition Release 006 (Main Paper -- Fourfold Ray):
  "Sigma_2-induction for Iarrobino-Kanev Conjecture 6.30:
   collapsing the half-plane n >= 5 to the fourfold ray"

Certifies bit-exactly at TWO independent primes p in {10007, 10009} (plus p = 10039 and
exhaustive finite-torus scans over F_13* and F_19* for the period-6 boundary-wavelet symbol),
with exact runtime float64 integer guards (< 2^52), pure-int64 nullspace residual assertions,
and independent pure-int64 rank cross-checks at p = 10009:

  Block 1: Five cyclic-graded fourfold-ray TNT base certificates (advancing the open ray to j >= 37):
           (4, 27) [k=13, Z/29Z, 140 mons], (4, 29) [k=14, Z/31Z, 160 mons],
           (4, 31) [k=15, Z/37Z, 162 mons], (4, 33) [k=16, Z/41Z, 174 mons],
           (4, 35) [k=17, Z/43Z, 195 mons].
  Block 2: Minimal 3-line triangle ('tri3', 3k + 2 monomials) deterministic Cauchy-Hankel family
           at k = 7, 8, 9 (codim = [2, 2] = 4), plus simplified variants tri3_hilbert, tri3_binom,
           and positive-real r-quadric superposition at k = 7, 8;
           plus Psi_2 zero-factorial degree-doubling and 4-quadric families at k = 7.
  Block 3: Hypersurface Sigma_{P^2} degree threshold d = 5:
           B = S/(z^4) fails (codim = 37, 43 at k = 5, 6), whereas
           B = S/(z^5) hits exact minimal codimension 3 at k = 6, 7 (codim = 10 at k = 5).
  Block 4: Edge-wavelet threshold d/8 on P_r = (x_0 x_2)^r - (x_1 x_3)^r:
           sub-critical r = 3 (d = 6) 3_1D_lines at k = 7, 8 (B_3-compressed, codim_S = 4) and
           overdetermined r = 6 (d = 12) H_k^{(6)} width-4 boundary wavelets (dim = 3),
           324 x 216 period-6 symbol rank 216/216 at p = 10009, 10039, and exhaustive
           0-drop scans across all (F_13^*)^2 (144 pts) and (F_19^*)^2 (324 pts).
"""

import math
import time
from collections import defaultdict
import numpy as np

PRIMES = (10007, 10009)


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
    """Centered exact reduction to [-(p-1)/2, (p-1)/2]."""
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


def is_nonsingular_schur(A_in, p, inv_tab, base=24):
    """Exact recursive Schur-complement certificate that square A_in is invertible mod p."""
    n = A_in.shape[0]
    if n == 0:
        return True
    invp = 1.0 / p
    assert n * ((p // 2 + 1) ** 2) + p < (1 << 52), "Schur exactness guard exceeded!"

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
    return rec_ns(A)


def lu_echelon_blas(M, p, blk=48):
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


def rank_blas(M, p, blk=48):
    if M.shape[0] > M.shape[1]:
        M = M.T
    return len(lu_echelon_blas(M, p, blk=blk)[1])


def certify_rank_at_least(P_mat, target_rk, p, inv_tab, rng):
    """Exact rank lower-bound certificate rk_Fp(P_mat) >= target_rk.
    Forms an explicit square target_rk x target_rk projection A_sq = Q @ P_mat @ R_col
    over F_p (so rk(A_sq) <= rk(P_mat) identically) and certifies det(A_sq) != 0 mod p
    via exact recursive Schur complement; falls back to full blocked LU if needed.
    """
    R, C = P_mat.shape
    assert R >= target_rk and C >= target_rk
    if target_rk >= 48:
        invp = 1.0 / p
        assert max(R, C) * 2 * (p - 1) < (1 << 52), "Projection exactness guard exceeded!"
        Pf = P_mat.astype(np.float64)
        _mc(Pf, p, invp)
        Q = rng.integers(-2, 3, size=(target_rk, R), dtype=np.int64).astype(np.float64)
        M1 = Q @ Pf
        _mc(M1, p, invp)
        if target_rk == C:
            A_sq = M1
        else:
            R_col = rng.integers(-2, 3, size=(C, target_rk), dtype=np.int64).astype(np.float64)
            A_sq = M1 @ R_col
            _mc(A_sq, p, invp)
        if is_nonsingular_schur(A_sq, p, inv_tab, base=24):
            return True
    return rank_blas(P_mat, p, blk=48) >= target_rk


def rank_int64(M, p):
    """Independent pure int64 Gaussian elimination (zero floating-point ops)."""
    A = np.array(M, dtype=np.int64, copy=True) % p
    R, C = A.shape
    if R > C:
        A = A.T.copy()
        R, C = C, R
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


def nullspace_fast(M, p, blk=48):
    """Exact right nullspace basis over F_p with pure-int64 residual assertion."""
    A_int = np.asarray(M, dtype=np.int64) % p
    R, C = A_int.shape
    if C == 0:
        return np.zeros((0, 0), dtype=np.int64)
    if R == 0:
        return np.eye(C, dtype=np.int64)
    invp = 1.0 / p
    U, pivs = lu_echelon_blas(A_int, p, blk=blk)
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
    assert C * (p - 1) ** 2 < (1 << 62)
    assert np.all((A_int @ ns.T) % p == 0), "Nullspace residual check failed!"
    return ns


def exact_products_block(IA, IB, pr_2d, D_out, p, same=False):
    """Vectorized pure-int64 assembly of all exact pairwise products IA[i] * IB[j]."""
    L1, nA = IA.shape
    L2 = IB.shape[0]
    assert nA * (p - 1) ** 2 < (1 << 62)
    if same:
        out = np.zeros((L1 * (L1 + 1) // 2, D_out), dtype=np.int64)
        rr = 0
        for i in range(L1):
            cnt = L1 - i
            blk = np.zeros((cnt, D_out), dtype=np.int64)
            for ia in np.flatnonzero(IA[i]):
                blk[:, pr_2d[ia]] += IA[i, ia] * IA[i:, :]
            out[rr:rr + cnt] = blk % p
            rr += cnt
        return out
    out = np.zeros((L1 * L2, D_out), dtype=np.int64)
    rr = 0
    for i in range(L1):
        blk = np.zeros((L2, D_out), dtype=np.int64)
        for ia in np.flatnonzero(IA[i]):
            blk[:, pr_2d[ia]] += IA[i, ia] * IB
        out[rr:rr + L2] = blk % p
        rr += L2
    return out


INV_TABS = {p: make_inv_tab(p) for p in PRIMES}


# ============================================================================
# BLOCK 1: CYCLIC DUAL-PRIME TNT CERTIFICATES FOR (4, 27) .. (4, 35)
# ============================================================================

def certify_cyclic_tnt(k, M, w, seed, int64_check=False):
    assert len(set(x % M for x in w)) == 4, "Weights must be distinct mod M!"
    trans_set = set(x % M for x in w)
    out_deg = 2 * k + 2
    B = 1 << out_deg.bit_length()
    strides = np.array([1, B, B * B], dtype=np.int64)

    def enc(mon_list):
        if not mon_list:
            return np.zeros(0, dtype=np.int64)
        return np.array(mon_list, dtype=np.int64)[:, 1:] @ strides

    mk, mk1, m2k1, m2k2 = [mons(4, d) for d in (k, k + 1, 2 * k + 1, out_deg)]
    wt = lambda m: (w[1] * m[1] + w[2] * m[2] + w[3] * m[3]) % M
    by_k, by_k1, by_2k1, by_2k2 = [defaultdict(list) for _ in range(4)]
    for m in mk: by_k[wt(m)].append(m)
    for m in mk1: by_k1[wt(m)].append(m)
    for m in m2k1: by_2k1[wt(m)].append(m)
    for m in m2k2: by_2k2[wt(m)].append(m)

    supp = by_2k1[0]
    rng = np.random.default_rng(seed)
    F_lut = np.zeros(B ** 3, dtype=np.int64)
    F_lut[enc(supp)] = rng.integers(1, 500, size=len(supp), dtype=np.int64)

    ck_codes = {v: enc(by_k[v]) for v in range(M)}
    ck1_codes = {v: enc(by_k1[v]) for v in range(M)}
    C_Z = {
        v: F_lut[ck_codes[(-v) % M][:, None] + ck1_codes[v][None, :]]
        for v in range(M)
    }

    out_lut = np.full(B ** 3, -1, dtype=np.int64)
    pr_map = {}
    for v2 in range(M):
        c2 = enc(by_2k2[v2])
        out_lut[c2] = np.arange(len(c2), dtype=np.int64)
        for vA in range(M):
            vB = (v2 - vA) % M
            if vB < vA:
                continue
            if len(ck1_codes[vA]) and len(ck1_codes[vB]):
                pr_map[(v2, vA, vB)] = out_lut[ck1_codes[vA][:, None] + ck1_codes[vB][None, :]]
        out_lut[c2] = -1

    dts = []
    for p in PRIMES:
        tp = time.time()
        inv_tab = INV_TABS[p]
        rng_proj = np.random.default_rng(seed + 1000 + p)
        I_by = {}
        tot_rk = 0
        for v in range(M):
            if not by_k[(-v) % M]:
                I_by[v] = np.eye(len(by_k1[v]), dtype=np.int64)
                continue
            ns = nullspace_fast(C_Z[v] % p, p, blk=48)
            rk_v = len(by_k1[v]) - len(ns)
            assert rk_v == len(by_k[(-v) % M])
            tot_rk += rk_v
            I_by[v] = ns
        assert tot_rk == len(mk)

        for v2 in range(M):
            n2 = len(by_2k2[v2])
            exp_cod = 1 if v2 in trans_set else 0
            target_rk = n2 - exp_cod
            blks = []
            for vA in range(M):
                vB = (v2 - vA) % M
                if vB < vA:
                    continue
                IA, IB = I_by[vA], I_by[vB]
                if len(IA) == 0 or len(IB) == 0:
                    continue
                blks.append(exact_products_block(IA, IB, pr_map[(v2, vA, vB)], n2, p, same=(vA == vB)))
            P_mat = np.vstack(blks)
            assert certify_rank_at_least(P_mat, target_rk, p, inv_tab, rng_proj), (
                f"(4,{2*k+1}) p={p} v2={v2}: failed target_rk={target_rk}/{n2}"
            )
            if int64_check and p == 10009 and v2 == 0:
                assert rank_int64(P_mat, p) == target_rk
        dts.append(f"{time.time() - tp:.2f}s")
    return len(supp), dts


def run_block1_ray_bases():
    print("=" * 78)
    print("BLOCK 1: Fourfold-Ray Cyclic Dual-Prime TNT Certificates (j = 27..35)")
    print("=" * 78)
    t0 = time.time()
    cases = [
        (13, 29, (0, 1, 4, 11), 24, True),
        (14, 31, (0, 1, 4, 13), 25, False),
        (15, 37, (0, 1, 4, 15), 42, False),
        (16, 41, (0, 1, 4, 15), 42, False),
        (17, 43, (0, 1, 5, 16), 42, True),
    ]
    for k, M, w, seed, i64 in cases:
        nsupp, dts = certify_cyclic_tnt(k, M, w, seed, int64_check=i64)
        d_comp = 2 * math.comb(4 + k, k)
        tag = " [+int64]" if i64 else ""
        print(
            f"  Base (4, {2*k+1:2d}) [k={k:2d}, d={d_comp:5d}, Z/{M}Z, w={w}, |supp|={nsupp:3d}] "
            f"PASSED (codim 4/4){tag} [{', '.join(dts)}]"
        )
    print(f"BLOCK 1 TOTAL: {time.time() - t0:.2f}s\n")


# ============================================================================
# BLOCK 2: MINIMAL 3-LINE CAUCHY-HANKEL FAMILY ('tri3'), Psi_2, 4-QUADRIC
# ============================================================================

def certify_tri3_batch(k, variants, int64_check=False):
    mk, mk1, m2k2 = mons(4, k), mons(4, k + 1), mons(4, 2 * k + 2)
    par_F = (k + 1) % 2
    c1_by = {par: [m for m in mk1 if (m[1] + m[2]) % 2 == par] for par in (0, 1)}
    c0_by = {par: [m for m in mk if (m[1] + m[2]) % 2 == (par_F - par) % 2] for par in (0, 1)}
    m2_by = {par2: [m for m in m2k2 if (m[1] + m[2]) % 2 == par2] for par2 in (0, 1)}
    idx2_by = {par2: {m: i for i, m in enumerate(m2_by[par2])} for par2 in (0, 1)}
    pr_tab = {}
    for par2 in (0, 1):
        for pA, pB in ([(0, 0), (1, 1)] if par2 == 0 else [(0, 1)]):
            pr_tab[(par2, pA, pB)] = np.array(
                [[idx2_by[par2][(a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])]
                  for b in c1_by[pB]] for a in c1_by[pA]],
                dtype=np.int64,
            )
    d = k // 2
    for variant in variants:
        for p in PRIMES:
            inv_tab = INV_TABS[p]
            rng_proj = np.random.default_rng(700 + 10 * k + p)
            F_dict = {}
            if variant == "cauchy":
                for t in range(k): F_dict[(t + 1, k - 1 - t, t, k + 1 - t)] = pow(2 * t + 1, p - 2, p)
                for t in range(k + 1):
                    F_dict[(t, k - t, t + 1, k - t)] = (3 * pow(3 * t + 2, p - 2, p)) % p
                    F_dict[(t, k + 1 - t, t, k - t)] = (5 * pow(5 * t + 3, p - 2, p)) % p
            elif variant == "hilbert":
                for t in range(k): F_dict[(t + 1, k - 1 - t, t, k + 1 - t)] = pow(t + 1, p - 2, p)
                for t in range(k + 1):
                    F_dict[(t, k - t, t + 1, k - t)] = pow(t + 1, p - 2, p)
                    F_dict[(t, k + 1 - t, t, k - t)] = pow(t + 1, p - 2, p)
            elif variant == "binom":
                for t in range(k): F_dict[(t + 1, k - 1 - t, t, k + 1 - t)] = math.comb(t + d, d) % p
                for t in range(k + 1):
                    F_dict[(t, k - t, t + 1, k - t)] = math.comb(t + d, d) % p
                    F_dict[(t, k + 1 - t, t, k - t)] = math.comb(t + d, d) % p
            elif variant == "rquad":
                r = d + 1
                l1, l2, l3 = list(range(1, r + 1)), list(range(2, r + 2)), list(range(3, r + 3))
                for t in range(k): F_dict[(t + 1, k - 1 - t, t, k + 1 - t)] = sum(pow(l, t, p) for l in l1) % p
                for t in range(k + 1):
                    F_dict[(t, k - t, t + 1, k - t)] = sum(pow(l, t, p) for l in l2) % p
                    F_dict[(t, k + 1 - t, t, k - t)] = sum(pow(l, t, p) for l in l3) % p
            assert len(F_dict) == 3 * k + 2
            I_by = {}
            tot_rk = 0
            for par in (0, 1):
                c1, c0 = c1_by[par], c0_by[par]
                C = np.array([[F_dict.get((a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]), 0)
                               for b in c1] for a in c0], dtype=np.int64)
                ns = nullspace_fast(C, p, blk=48)
                tot_rk += len(c1) - len(ns)
                I_by[par] = ns
            assert tot_rk == len(mk)
            for par2 in (0, 1):
                C2 = len(m2_by[par2])
                pairs_par = [(0, 0), (1, 1)] if par2 == 0 else [(0, 1)]
                blks = [exact_products_block(I_by[pA], I_by[pB], pr_tab[(par2, pA, pB)], C2, p, same=(pA == pB))
                        for pA, pB in pairs_par]
                P_mat = np.vstack(blks)
                assert certify_rank_at_least(P_mat, C2 - 2, p, inv_tab, rng_proj), f"{variant} k={k} p={p} par={par2}"
                if int64_check and variant == "cauchy" and p == 10009 and par2 == 0:
                    assert rank_int64(P_mat, p) == C2 - 2


def run_block2_structured_families():
    print("=" * 78)
    print("BLOCK 2: Minimal 3-Line Family ('tri3', k=7..9), Psi_2, & 4-Quadric (k=7)")
    print("=" * 78)
    t0 = time.time()
    certify_tri3_batch(7, ["cauchy", "hilbert", "binom", "rquad"], int64_check=True)
    certify_tri3_batch(8, ["cauchy", "hilbert", "binom", "rquad"])
    certify_tri3_batch(9, ["cauchy"])
    print(f"  [2A] tri3_cauchy (k=7,8,9; 23,26,29 mons) + hilbert/binom/r-quadric (k=7,8) "
          f"PASSED codim=[2,2]=4 [+int64] ({time.time() - t0:.2f}s)")

    t1 = time.time()
    mk7, mk17, m15, m16 = mons(4, 7), mons(4, 8), mons(4, 15), mons(4, 16)
    idx15 = {m: i for i, m in enumerate(m15)}
    idx16 = {m: i for i, m in enumerate(m16)}
    cat7_idx = np.array([[idx15[tuple(a[t] + b[t] for t in range(4))] for b in mk17] for a in mk7], dtype=np.int64)
    pr7_idx = np.array([[idx16[tuple(a[t] + b[t] for t in range(4))] for b in mk17] for a in mk17], dtype=np.int64)
    m_G3 = mons(4, 7)
    G3_Z = np.random.default_rng(314).integers(1, 500, size=len(m_G3), dtype=np.int64)
    F_psi_Z = np.zeros(len(m15), dtype=np.int64)
    for i_g, a in enumerate(m_G3):
        for var in range(4):
            mm = tuple(2 * a[t] + (1 if t == var else 0) for t in range(4))
            F_psi_Z[idx15[mm]] += G3_Z[i_g]
    F_q7_Z = np.zeros(len(m15), dtype=np.int64)
    cs = (1, 2, 3, 5)
    for var in range(4):
        for tup in mk7:
            mm = [2 * x for x in tup]
            mm[var] += 1
            coeff = math.factorial(7) * (3 ** tup[var]) * cs[var]
            for j_v in range(4):
                coeff //= math.factorial(tup[j_v])
            for j_v in range(4):
                coeff *= math.factorial(mm[j_v])
            F_q7_Z[idx15[tuple(mm)]] += coeff
    for p in PRIMES:
        inv_tab = INV_TABS[p]
        rng_p = np.random.default_rng(910 + p)
        for F_src in (F_psi_Z, F_q7_Z):
            F = F_src % p
            Cat = F[cat7_idx]
            Ik1 = nullspace_fast(Cat, p, blk=48)
            assert len(mk17) - len(Ik1) == len(mk7)
            P_mat = exact_products_block(Ik1, Ik1, pr7_idx, len(m16), p, same=True)
            assert certify_rank_at_least(P_mat, len(m16) - 4, p, inv_tab, rng_p)
    print(f"  [2B] Psi_2 degree-doubling (k=7) & 4-quadric family (k=7) PASSED codim=4/4 ({time.time() - t1:.2f}s)")
    print(f"BLOCK 2 TOTAL: {time.time() - t0:.2f}s\n")


# ============================================================================
# BLOCK 3: HYPERSURFACE DEGREE THRESHOLD S/(z^4) VS S/(z^5)
# ============================================================================

def run_block3_thick_hyperplane():
    print("=" * 78)
    print("BLOCK 3: Hypersurface Multiplicity Threshold S/(z^4) vs S/(z^5)")
    print("=" * 78)
    t0 = time.time()
    thick_prep = {}
    for d_t, ks in ((4, (5, 6)), (5, (5, 6, 7))):
        for k in ks:
            mk = [m for m in mons(4, k) if m[3] < d_t]
            mk1 = [m for m in mons(4, k + 1) if m[3] < d_t]
            m2k1 = [m for m in mons(4, 2 * k + 1) if m[3] < d_t]
            m2k2 = [m for m in mons(4, 2 * k + 2) if m[3] < d_t]
            idx2k1 = {m: i for i, m in enumerate(m2k1)}
            idx2k2 = {m: i for i, m in enumerate(m2k2)}
            F_Z = np.random.default_rng(1000 * d_t + k).integers(1, 500, size=len(m2k1), dtype=np.int64)
            sent_c = len(m2k1)
            cat_idx = np.full((len(mk), len(mk1)), sent_c, dtype=np.int64)
            for i2, b in enumerate(mk):
                for i1, a in enumerate(mk1):
                    if a[3] + b[3] < d_t:
                        cat_idx[i2, i1] = idx2k1[tuple(a[t] + b[t] for t in range(4))]
            sent_p = len(m2k2)
            pr_idx = np.full((len(mk1), len(mk1)), sent_p, dtype=np.int64)
            for i1, a in enumerate(mk1):
                for i2, b in enumerate(mk1):
                    if a[3] + b[3] < d_t:
                        pr_idx[i1, i2] = idx2k2[tuple(a[t] + b[t] for t in range(4))]
            thick_prep[(d_t, k)] = (F_Z, cat_idx, pr_idx, len(mk), len(m2k2))

    for p in PRIMES:
        c_d4, c_d5 = [], []
        for d_t, ks, out_list in ((4, (5, 6), c_d4), (5, (5, 6, 7), c_d5)):
            for k in ks:
                F_Z, cat_idx, pr_idx, n_mk, n_m2k2 = thick_prep[(d_t, k)]
                F_pad = np.append(F_Z % p, 0)
                Cat = F_pad[cat_idx]
                Ik1 = nullspace_fast(Cat, p, blk=48)
                assert Cat.shape[1] - len(Ik1) == n_mk
                P_pad = exact_products_block(Ik1, Ik1, pr_idx, n_m2k2 + 1, p, same=True)
                out_list.append(n_m2k2 - rank_blas(P_pad[:, :n_m2k2], p, blk=48))
        assert c_d4 == [37, 43] and c_d5 == [10, 3, 3]
        print(f"  [p={p}] S/(z^4) codims (k=5,6) = {c_d4} (FAILS); S/(z^5) codims (k=5,6,7) = {c_d5} (HITS MIN 3!)")
    print(f"BLOCK 3 TOTAL: {time.time() - t0:.2f}s\n")


# ============================================================================
# BLOCK 4: EDGE-WAVELET THRESHOLD d/8 -- 3_1D_LINES (d=6) & H_k^{(6)} (d=12)
# ============================================================================

def check_3_1D_lines(k, lams=(1, 2, 3)):
    mk, mk1, m2k1, m2k2 = [mons(4, d) for d in (k, k + 1, 2 * k + 1, 2 * k + 2)]
    idx2k1 = {m: i for i, m in enumerate(m2k1)}
    idx2k2 = {m: i for i, m in enumerate(m2k2)}
    pr = np.array([[idx2k2[(a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])]
                    for b in mk1] for a in mk1], dtype=np.int64)
    exp_B = len(mk) - len(mons(4, k - 6))
    for p in PRIMES:
        inv_tab = INV_TABS[p]
        rng_proj = np.random.default_rng(3100 + 10 * k + p)
        H = np.zeros(len(m2k1), dtype=np.int64)
        for i, m in enumerate(m2k1):
            X, Y = m[1] + m[2], m[0] + m[1]
            if (X, Y) in ((k + 1, k + 1), (k + 1, k)):
                H[i] = (H[i] + pow(lams[0], m[0], p)) % p
            if (X, Y) in ((k + 1, k + 1), (k, k + 1)):
                H[i] = (H[i] + pow(lams[1], m[0], p)) % p
            if (X, Y) in ((k + 1, k + 1), (k, k)):
                H[i] = (H[i] + pow(lams[2], m[0], p)) % p
        C = np.array([[H[idx2k1[(a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])]]
                       for b in mk1] for a in mk], dtype=np.int64)
        ns = nullspace_fast(C, p, blk=48)
        assert len(mk1) - len(ns) == exp_B
        P_mat = exact_products_block(ns, ns, pr, len(m2k2), p, same=True)
        assert certify_rank_at_least(P_mat, len(m2k2) - 4, p, inv_tab, rng_proj)


def check_H6_symbol(p, coset_scan=False):
    for g in range(2, p):
        w = pow(g, (p - 1) // 6, p)
        if w != 1 and all(pow(w, j, p) != 1 for j in range(1, 6)):
            lams6 = tuple(pow(w, j, p) for j in range(6))
            prim_g = g
            break
    r, k0 = 6, 18
    shifts = [(0, 0), (0, 1), (1, 0), (1, 1), (0, 0), (1, 1)]
    cell_var_idx = {}
    n_vars = 0
    for X in range(k0 + 2):
        for Y in range(k0 + 2):
            dS = min(r, min(X, Y, k0 + 1 - X, k0 + 1 - Y) + 1)
            cell_var_idx[(X, Y)] = (n_vars, dS, max(0, Y - X))
            n_vars += dS
    eqs = []
    for X in range(1, k0 + 2):
        for Y in range(1, k0 + 2):
            a0_lo = max(0, X - Y)
            a0_hi = min(k0 + 1 - Y, X - 1)
            for s_a in range(min(r, a0_hi - a0_lo + 1)):
                a0 = a0_lo + s_a
                row = np.zeros(n_vars, dtype=np.int64)
                for li, (dx, dy) in enumerate(shifts):
                    cx, cy = X - dx, Y - dy
                    if 0 <= cx <= k0 + 1 and 0 <= cy <= k0 + 1:
                        lam = lams6[li]
                        wl = pow(lam, a0, p)
                        v0, dS, amin = cell_var_idx[(cx, cy)]
                        for j in range(dS):
                            row[v0 + j] = (row[v0 + j] + wl * pow(lam, amin + j, p)) % p
                eqs.append(row)
    M_eq = np.array(eqs, dtype=np.int64)

    def get_w4(pred, sx, sy):
        kv, kc = [], []
        for (X, Y), (v0, dS, amin) in cell_var_idx.items():
            if pred(X, Y):
                kc.append((X, Y, v0, dS, amin))
                kv.extend(range(v0, v0 + dS))
        sub = M_eq[:, kv]
        ns = nullspace_fast(sub[np.any(sub != 0, axis=1)], p, blk=48)
        assert len(ns) == 3
        polys = []
        for ri in range(3):
            d_list = [{} for _ in range(r)]
            pos = 0
            for (X, Y, v0, dS, amin) in kc:
                cs = ns[ri, pos:pos + dS]
                pos += dS
                if not np.any(cs):
                    continue
                for li, lam in enumerate(lams6):
                    invY = pow(lam, (-Y) % (p - 1), p)
                    val = (sum(int(cs[j]) * pow(lam, amin + j, p) for j in range(dS)) * invY) % p
                    if val:
                        d_list[li][(X - sx, Y - sy)] = val
            polys.append(d_list)
        return polys

    L_by_r = [get_w4(lambda X, Y, y0=y0: X <= 5 and y0 <= Y <= y0 + 3, 0, y0) for y0 in range(6, 12)]
    B_by_r = [get_w4(lambda X, Y, x0=x0: Y <= 5 and x0 <= X <= x0 + 3, x0, 0) for x0 in range(6, 12)]

    def eval_2d(pd, u, v):
        s = 0
        for (i, j), c in pd.items():
            s = (s + c * pow(u, i, p) * pow(v, j, p)) % p
        return s

    if coset_scan:
        n_cos = (p - 1) // 6
        reps = [pow(prim_g, e, p) for e in range(n_cos)]
        pts_test = [(u, v) for u in reps for v in reps]
    else:
        pts_test = [(1, 1), (2, 1), (7, 13)]

    for u0, v0 in pts_test:
        pts = [(li, (u0 * lams6[a]) % p, (v0 * lams6[b]) % p) for li in range(6) for a in range(6) for b in range(6)]
        L_ev = np.zeros((18, 216), dtype=np.int64)
        B_ev = np.zeros((18, 216), dtype=np.int64)
        for yr in range(6):
            for ri in range(3):
                for col, (li, uu, vv) in enumerate(pts):
                    L_ev[3 * yr + ri, col] = (pow(vv, yr, p) * eval_2d(L_by_r[yr][ri][li], uu, vv)) % p
        for xr in range(6):
            for si in range(3):
                for col, (li, uu, vv) in enumerate(pts):
                    B_ev[3 * xr + si, col] = (pow(uu, xr, p) * eval_2d(B_by_r[xr][si][li], uu, vv)) % p
        S324 = (L_ev[:, None, :] * B_ev[None, :, :]).reshape(324, 216) % p
        assert rank_blas(S324, p, blk=48) == 216


def run_block4_wavelet_symbol():
    print("=" * 78)
    print("BLOCK 4: Edge-Wavelet Threshold -- 3_1D_lines (d=6) & H_k^(6) Symbol (d=12)")
    print("=" * 78)
    t0 = time.time()
    check_3_1D_lines(7)
    check_3_1D_lines(8)
    print(f"  [4A] 3_1D_lines (d=6, k=7,8) B_3-compressed & codim_S(I^2)=4 DUAL-PRIME PASS ({time.time() - t0:.2f}s)")
    t1 = time.time()
    check_H6_symbol(10009, coset_scan=False)
    check_H6_symbol(10039, coset_scan=False)
    check_H6_symbol(13, coset_scan=True)
    check_H6_symbol(19, coset_scan=True)
    print(f"  [4B] H_k^(6) (d=12) width-4 wavelets (dim=3), 324x216 rk=216/216 (p=10009,10039), "
          f"0/144 drops on (F_13*)^2 & 0/324 drops on (F_19*)^2 PASS ({time.time() - t1:.2f}s)")
    print(f"BLOCK 4 TOTAL: {time.time() - t0:.2f}s\n")


if __name__ == "__main__":
    t_all = time.time()
    run_block1_ray_bases()
    run_block2_structured_families()
    run_block3_thick_hyperplane()
    run_block4_wavelet_symbol()
    print("=" * 78)
    print(f"ALL FOURFOLD-RAY DUAL-PRIME CERTIFICATES PASSED BIT-EXACTLY IN {time.time() - t_all:.2f}s!")
    print("=" * 78)
