#!/usr/bin/env python3
"""
Bit-Exact Dual-Prime Verification Suite for Information Composition Release 006 (Main Paper):
  "Sigma_2-induction for Iarrobino-Kanev Conjecture 6.30:
   collapsing the half-plane n >= 5 to the fourfold ray"

Independently certifies the algebraic engine cross-checks and the 12 base cases
through j = 25 at TWO primes p in {10007, 10009}, with exact runtime integer-precision
guards on blocked BLAS-3 elimination (blk = 64, blk * (p - 1)^2 < 2^52), pure-int64
nullspace residual assertions, and pure-int64 rank cross-checks:

  Block 1: Explicit 8-term Z/4Z-cyclic quintic H_cyc^{(4,5)} (m = 4, k = 2):
           compression (10/10), explicit 10-element basis of I_3, S_1 * I_3 = I_4 (31/31),
           9 explicit linear syzygies, rk(L(0,0,1,-1)) = 9, and V_d = S_d * id
           for all -3 <= d <= 3; plus sharpness check dim V_1(H) = 5 > 4 at (m = 4, k = 4).
  Block 2: Algebraic engine checks for Theorem 1 (n >= 5, k >= 2):
           exact Legendre-polynomial integral S(k) > 0 (k = 4, 6, 8, 10),
           Harmonic Saturation S_{k-1}(C^d) * H_k(C^d) = S_{2k-1}(C^d),
           m = 3 Near-Socle Generation base (odd & even k),
           rank-2 two-point limiting system L(H; y_1^{(2k-2)} + y_2^{(2k-2)}, r_4^{2k-4}, P_0)
           at (m = 4, k = 3) and (m = 4, k = 4) (ker dim = 1), and Sigma_2-limit I_lim at (6, 5).
  Block 3: (7, 3) exception confirmation (codim = 8 > 7) and direct (7, 5) bypass
           TNT witness (Z/7Z-weights, codims = [1]*7 = 7/7) at p = 10007 and p = 10009.
  Block 4: Five n = 5 infinite-family base witnesses (5, 5), (5, 7), (5, 9), (5, 11), (5, 13)
           (Z/5Z-weights, codims = [1]*5 = 5/5) at p = 10007 and p = 10009.
  Block 5: Six n = 4 infinite-family base witnesses (4, 15), (4, 17), (4, 19), (4, 21),
           (4, 23), (4, 25) via mod-11 grading wt = (0, 1, 3, 7) mod 11 and base-32
           exponent encoding (codims = [1,1,0,1,0,0,0,1,0,0,0], sum 4/4) at p = 10007, 10009.
"""
import time
import math
from fractions import Fraction
from itertools import combinations_with_replacement
import numpy as np

PRIMES = (10007, 10009)


# =============================================================================
# Core Exact Linear Algebra Modulo Prime p
# =============================================================================
def mons(n, d):
    if d < 0:
        return []
    out = []
    for c in combinations_with_replacement(range(n), d):
        v = [0] * n
        for i in c:
            v[i] += 1
        out.append(tuple(v))
    return out


def inv_mod(a, p):
    return pow(int(a) % p, p - 2, p)


def rank_int64(A, p):
    """Pure int64 exact rank over F_p (zero floating point; used for cross-checks)."""
    M = np.array(A, dtype=np.int64) % p
    m, n = M.shape
    if m == 0 or n == 0:
        return 0
    if m > n:
        M = M.T.copy()
        m, n = n, m
    r = 0
    for c in range(n):
        if r >= m:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        i = r + int(nz[0])
        if i != r:
            M[[r, i]] = M[[i, r]]
        inv = inv_mod(M[r, c], p)
        M[r, c:] = (M[r, c:] * inv) % p
        if r + 1 < m:
            fac = M[r + 1:, c]
            nz2 = np.nonzero(fac)[0]
            if len(nz2):
                M[r + 1 + nz2, c:] = (M[r + 1 + nz2, c:] - fac[nz2, None] * M[r, c:]) % p
        r += 1
    return r


def rank_mod_blas(A, p, blk=64):
    """Bit-exact blocked Gaussian elimination over F_p with runtime exactness guard."""
    assert blk * (p - 1) ** 2 < (1 << 52), "Exact float64 integer guard failed!"
    M = np.array(A, dtype=np.float64) % p
    m, n = M.shape
    if m == 0 or n == 0:
        return 0
    if m > n:
        M = M.T.copy()
        m, n = n, m
    r = 0
    c = 0
    while r < m and c < n:
        r0 = r
        c1 = min(c + blk, n)
        panel_piv = []
        L_mat = np.zeros((m - r0, c1 - c), dtype=np.float64)
        for col in range(c, c1):
            if r >= m:
                break
            nz = np.nonzero(M[r:, col])[0]
            if len(nz) == 0:
                continue
            i = r + int(nz[0])
            if i != r:
                M[[r, i]] = M[[i, r]]
                if r > r0:
                    L_mat[[r - r0, i - r0], :len(panel_piv)] = L_mat[[i - r0, r - r0], :len(panel_piv)]
            inv = float(inv_mod(int(M[r, col]), p))
            M[r, col:c1] = (M[r, col:c1] * inv) % p
            k_idx = len(panel_piv)
            if r + 1 < m:
                fac = M[r + 1:, col].copy()
                L_mat[r + 1 - r0:, k_idx] = fac
                nz2 = np.nonzero(fac)[0]
                if len(nz2):
                    M[r + 1 + nz2, col:c1] = (M[r + 1 + nz2, col:c1] - np.outer(fac[nz2], M[r, col:c1])) % p
            panel_piv.append((col, inv))
            r += 1
        k_piv = len(panel_piv)
        if k_piv > 0 and c1 < n:
            for j in range(k_piv):
                M[r0 + j, c1:] = (M[r0 + j, c1:] * panel_piv[j][1]) % p
                if j + 1 < k_piv:
                    fac = L_mat[j + 1:k_piv, j]
                    nz2 = np.nonzero(fac)[0]
                    if len(nz2):
                        M[r0 + j + 1 + nz2, c1:] = (M[r0 + j + 1 + nz2, c1:] - np.outer(fac[nz2], M[r0 + j, c1:])) % p
            if r < m:
                prod = L_mat[k_piv:, :k_piv] @ M[r0:r, c1:]
                assert np.max(np.abs(prod)) < (1 << 52)
                M[r:, c1:] = (M[r:, c1:] - prod) % p
        c = c1
    return r


def nullspace_mod_blas(A, p, blk=64):
    """Bit-exact right nullspace of A (m x n) over F_p with pure-int64 residual check."""
    assert blk * (p - 1) ** 2 < (1 << 52)
    A_int = np.array(A, dtype=np.int64) % p
    M = A_int.astype(np.float64)
    m, n = M.shape
    r = 0
    c = 0
    pivs = []
    while r < m and c < n:
        r0 = r
        c1 = min(c + blk, n)
        panel_piv = []
        L_mat = np.zeros((m - r0, c1 - c), dtype=np.float64)
        for col in range(c, c1):
            if r >= m:
                break
            nz = np.nonzero(M[r:, col])[0]
            if len(nz) == 0:
                continue
            i = r + int(nz[0])
            if i != r:
                M[[r, i]] = M[[i, r]]
                if r > r0:
                    L_mat[[r - r0, i - r0], :len(panel_piv)] = L_mat[[i - r0, r - r0], :len(panel_piv)]
            inv = float(inv_mod(int(M[r, col]), p))
            M[r, col:c1] = (M[r, col:c1] * inv) % p
            k_idx = len(panel_piv)
            if r + 1 < m:
                fac = M[r + 1:, col].copy()
                L_mat[r + 1 - r0:, k_idx] = fac
                nz2 = np.nonzero(fac)[0]
                if len(nz2):
                    M[r + 1 + nz2, col:c1] = (M[r + 1 + nz2, col:c1] - np.outer(fac[nz2], M[r, col:c1])) % p
            panel_piv.append((col, inv))
            pivs.append(col)
            r += 1
        k_piv = len(panel_piv)
        if k_piv > 0 and c1 < n:
            for j in range(k_piv):
                M[r0 + j, c1:] = (M[r0 + j, c1:] * panel_piv[j][1]) % p
                if j + 1 < k_piv:
                    fac = L_mat[j + 1:k_piv, j]
                    nz2 = np.nonzero(fac)[0]
                    if len(nz2):
                        M[r0 + j + 1 + nz2, c1:] = (M[r0 + j + 1 + nz2, c1:] - np.outer(fac[nz2], M[r0 + j, c1:])) % p
            if r < m:
                prod = L_mat[k_piv:, :k_piv] @ M[r0:r, c1:]
                assert np.max(np.abs(prod)) < (1 << 52)
                M[r:, c1:] = (M[r:, c1:] - prod) % p
        c = c1
    piv_set = set(pivs)
    free = [j for j in range(n) if j not in piv_set]
    if not free:
        return np.zeros((0, n), dtype=np.int64), r
    U = M[:r, pivs]
    F = (-M[:r, free]) % p
    for row in range(r - 1, 0, -1):
        fac = U[:row, row]
        nz = np.nonzero(fac)[0]
        if len(nz):
            F[nz] = (F[nz] - np.outer(fac[nz], F[row])) % p
    ns = np.zeros((len(free), n), dtype=np.int64)
    for k, fc in enumerate(free):
        ns[k, fc] = 1
    ns[:, pivs] = F.T.astype(np.int64) % p
    assert n * (p - 1) ** 2 < (1 << 62)
    assert np.all((A_int @ ns.T) % p == 0), "Nullspace residual check failed!"
    return ns, r


def solve_int64(A, B, p):
    """Pure int64 exact solver for A @ X = B mod p."""
    A_int = np.array(A, dtype=np.int64) % p
    B_int = np.array(B, dtype=np.int64) % p
    m, k = A_int.shape
    Aug = np.hstack([A_int, B_int])
    r = 0
    pivs = []
    for c in range(k):
        if r >= m:
            break
        nz = np.nonzero(Aug[r:, c])[0]
        if len(nz) == 0:
            continue
        i = r + int(nz[0])
        if i != r:
            Aug[[r, i]] = Aug[[i, r]]
        inv = inv_mod(Aug[r, c], p)
        Aug[r, c:] = (Aug[r, c:] * inv) % p
        if r + 1 < m:
            fac = Aug[r + 1:, c]
            nz2 = np.nonzero(fac)[0]
            if len(nz2):
                Aug[r + 1 + nz2, c:] = (Aug[r + 1 + nz2, c:] - fac[nz2, None] * Aug[r, c:]) % p
        pivs.append(c)
        r += 1
    for row in range(r - 1, 0, -1):
        pc = pivs[row]
        fac = Aug[:row, pc]
        nz = np.nonzero(fac)[0]
        if len(nz):
            Aug[nz, pc:] = (Aug[nz, pc:] - fac[nz, None] * Aug[row, pc:]) % p
    assert np.all(Aug[r:, k:] % p == 0), "Inconsistent linear system!"
    X = np.zeros((k, B_int.shape[1]), dtype=np.int64)
    for row, pc in enumerate(pivs):
        X[pc] = Aug[row, k:] % p
    assert np.all((A_int @ X - B_int) % p == 0), "Solver residual failed!"
    return X


def cat_matrix(F_dict, n, d1, d2):
    m1, m2 = mons(n, d1), mons(n, d2)
    idx2 = {v: i for i, v in enumerate(m2)}
    M = np.zeros((len(m2), len(m1)), dtype=np.int64)
    for j, a in enumerate(m1):
        for b, val in F_dict.items():
            rem = tuple(b[t] - a[t] for t in range(n))
            if all(x >= 0 for x in rem):
                M[idx2[rem], j] = (M[idx2[rem], j] + val)
    return M, m1, m2


# =============================================================================
# BLOCK 1: Explicit Cyclic Quintic H_cyc^{(4,5)} (m = 4, k = 2) & V_d Sharpness
# =============================================================================
def verify_block1_hcyc45():
    t0 = time.time()
    print("=== BLOCK 1: Explicit 8-Term Cyclic Quintic H_cyc^(4,5) & m=4 V_d Sharpness ===")
    H_cyc = {}
    for i in range(4):
        e1 = [0] * 4
        e1[i] = 4
        e1[(i + 1) % 4] = 1
        H_cyc[tuple(e1)] = 1
        e2 = [0] * 4
        e2[i] = 3
        e2[(i + 1) % 4] = 1
        e2[(i + 3) % 4] = 1
        H_cyc[tuple(e2)] = 1
    assert len(H_cyc) == 8

    m3 = mons(4, 3)
    m4 = mons(4, 4)
    idx3 = {v: i for i, v in enumerate(m3)}
    idx4 = {v: i for i, v in enumerate(m4)}

    B_rows = np.zeros((10, len(m3)), dtype=np.int64)
    for i in range(4):
        v = [0] * 4; v[i] = 2; v[(i + 2) % 4] = 1
        B_rows[i, idx3[tuple(v)]] = 1
    for i in range(4):
        v1 = [0] * 4; v1[i] = 2; v1[(i + 1) % 4] = 1
        v2 = [0] * 4; v2[i] = 1; v2[(i + 1) % 4] = 1; v2[(i - 1) % 4] = 1
        v3 = [0] * 4; v3[(i - 1) % 4] = 2; v3[(i + 2) % 4] = 1
        B_rows[4 + i, idx3[tuple(v1)]] = 1
        B_rows[4 + i, idx3[tuple(v2)]] = -1
        B_rows[4 + i, idx3[tuple(v3)]] = -1
    for j in range(2):
        v1 = [0] * 4; v1[j] = 3
        v2 = [0] * 4; v2[j] = 2; v2[(j - 1) % 4] = 1
        v3 = [0] * 4; v3[j + 2] = 3
        v4 = [0] * 4; v4[j + 2] = 2; v4[(j + 1) % 4] = 1
        B_rows[8 + j, idx3[tuple(v1)]] = 1
        B_rows[8 + j, idx3[tuple(v2)]] = -1
        B_rows[8 + j, idx3[tuple(v3)]] = -1
        B_rows[8 + j, idx3[tuple(v4)]] = 1

    def lin_entry(spec):
        row = np.zeros(40, dtype=np.int64)
        for j_b, coeffs in spec.items():
            for var_i, val in coeffs.items():
                row[var_i * 10 + j_b] = val
        return row

    syz_specs = [
        {0: {2: 1}, 2: {0: -1}},                                                   # S1
        {1: {3: 1}, 3: {1: -1}},                                                   # S2
        {0: {1: -1}, 2: {3: 1}, 4: {2: 1, 1: -1}, 6: {3: 1, 0: -1}},              # R13
        {1: {2: -1}, 3: {0: 1}, 5: {3: 1, 2: -1}, 7: {0: 1, 1: -1}},              # R24
        {0: {3: -1}, 2: {1: -1, 3: -1}, 4: {0: -1}, 5: {2: -1}, 7: {2: -1}, 8: {1: 1}},  # T1
        {1: {0: -1}, 3: {2: -1, 0: -1}, 5: {1: -1}, 6: {3: -1}, 4: {3: -1}, 9: {2: 1}},  # T2
        {2: {1: 1}, 0: {3: 1, 1: 1}, 6: {2: 1}, 7: {0: 1}, 5: {0: 1}, 8: {3: 1}},        # T3
        {3: {2: 1}, 1: {0: 1, 2: 1}, 7: {3: 1}, 4: {1: 1}, 6: {1: 1}, 9: {0: 1}},        # T4
        {0: {1: 1, 3: 2}, 1: {0: -2, 2: -1}, 2: {1: 2, 3: 1}, 3: {0: -1, 2: -2},
         4: {1: -1, 2: -1}, 5: {2: 1, 3: 1}, 6: {3: -1, 0: -1}, 7: {0: 1, 1: 1}},        # Q
    ]
    Syz9 = np.array([lin_entry(s) for s in syz_specs], dtype=np.int64)

    M_cat, _, _ = cat_matrix(H_cyc, 4, 3, 2)
    assert np.all(M_cat @ B_rows.T == 0), "Explicit basis failed to annihilate H_cyc over Z!"

    S1I = np.zeros((40, len(m4)), dtype=np.int64)
    for i in range(4):
        for j in range(10):
            for ia in np.nonzero(B_rows[j])[0]:
                a = list(m3[ia]); a[i] += 1
                S1I[i * 10 + j, idx4[tuple(a)]] += B_rows[j, ia]
    assert np.all(Syz9 @ S1I == 0), "Explicit 9 syzygies failed over Z!"

    pt = (0, 0, 1, -1)
    L_pt = np.zeros((9, 10), dtype=np.int64)
    for s in range(9):
        for i in range(4):
            L_pt[s] += pt[i] * Syz9[s, i * 10:(i + 1) * 10]

    for p in PRIMES:
        assert rank_int64(M_cat, p) == 10
        assert rank_int64(B_rows, p) == 10
        assert rank_int64(S1I, p) == 31
        assert rank_int64(Syz9, p) == 9
        assert rank_int64(L_pt, p) == 9
        vd_list = []
        for d in range(-3, 4):
            md = mons(4, 3 + d)
            md1 = mons(4, 4 + d)
            n_md, n_md1 = len(md), len(md1)
            idx_d1 = {v: i for i, v in enumerate(md1)}
            shift_idx = [
                np.array([idx_d1[tuple(mt[t] + (1 if t == i else 0) for t in range(4))] for mt in md], dtype=np.int64)
                for i in range(4)
            ]
            n_unk = 10 * n_md
            n_eq = 9 * n_md1
            Eq = np.zeros((n_eq, n_unk), dtype=np.int64)
            im_arr = np.arange(n_md, dtype=np.int64)
            for s in range(9):
                base_r = s * n_md1
                for i in range(4):
                    rows_i = base_r + shift_idx[i]
                    c_vec = Syz9[s, i * 10:(i + 1) * 10]
                    for j in np.nonzero(c_vec)[0]:
                        Eq[rows_i, j * n_md + im_arr] = (Eq[rows_i, j * n_md + im_arr] + c_vec[j]) % p
            rk = rank_mod_blas(Eq, p)
            dim_Vd = n_unk - rk
            exp_dim = len(mons(4, d)) if d >= 0 else 0
            assert dim_Vd == exp_dim, f"V_{d} mismatch at p={p}: {dim_Vd} vs {exp_dim}"
            vd_list.append((d, dim_Vd))
        print(f"  [p={p}] H_cyc^(4,5) PASSED: Cat_2=10/10, S1*I3=31/31, rk(L(0,0,1,-1))=9/9, V_d={vd_list}")

    # Sharpness check at (m = 4, k = 4) using Z/5Z weights (0, 1, 2, 3) mod 5:
    rng4 = np.random.default_rng(104)
    p = PRIMES[0]
    wt5 = lambda a: (a[1] + 2 * a[2] + 3 * a[3]) % 5
    F4_9 = {a: int(rng4.integers(1, p)) for a in mons(4, 9) if wt5(a) == 0}
    M9, m5_4, m4_4 = cat_matrix(F4_9, 4, 5, 4)
    I9_rows, I9_wts = [], []
    for w in range(5):
        cols = [i for i, a in enumerate(m5_4) if wt5(a) == w]
        rows = [i for i, a in enumerate(m4_4) if wt5(a) == (-w) % 5]
        ns_w, rk_w = nullspace_mod_blas(M9[np.ix_(rows, cols)], p)
        assert rk_w == len(rows)
        for rv in ns_w:
            full = np.zeros(len(m5_4), dtype=np.int64); full[cols] = rv
            I9_rows.append(full); I9_wts.append(w)
    I9 = np.array(I9_rows, dtype=np.int64)
    assert len(I9) == 21
    m6_4 = mons(4, 6); idx6 = {v: i for i, v in enumerate(m6_4)}
    syzs9_list, syz9_wts = [], []
    for W in range(5):
        rows_W = [i for i, a in enumerate(m6_4) if wt5(a) == W]
        idx_r = {ri: j for j, ri in enumerate(rows_W)}
        vpairs = [(i, j) for i in range(4) for j in range(21) if (i + I9_wts[j]) % 5 == W]
        SM = np.zeros((len(rows_W), len(vpairs)), dtype=np.int64)
        for ck, (i, j) in enumerate(vpairs):
            for ia in np.nonzero(I9[j])[0]:
                a = list(m5_4[ia]); a[i] += 1
                SM[idx_r[idx6[tuple(a)]], ck] = (SM[idx_r[idx6[tuple(a)]], ck] + I9[j, ia]) % p
        ns_s, _ = nullspace_mod_blas(SM, p)
        for sv in ns_s:
            full = np.zeros(4 * 21, dtype=np.int64)
            for ck, (i, j) in enumerate(vpairs):
                full[i * 21 + j] = sv[ck]
            syzs9_list.append(full); syz9_wts.append(W)
    syzs9 = np.array(syzs9_list, dtype=np.int64)
    assert len(syzs9) == 20
    pt4 = rng4.integers(1, p, size=4)
    La9 = np.zeros((20, 21), dtype=np.int64)
    for s in range(20):
        for i in range(4):
            La9[s] = (La9[s] + pt4[i] * syzs9[s, i * 21:(i + 1) * 21]) % p
    assert rank_int64(La9, p) == 19
    v9_dims = {}
    for d in (-3, 0, 1):
        md = mons(4, 5 + d); md1 = mons(4, 6 + d); idx_d1 = {v: i for i, v in enumerate(md1)}
        md_w = [[i for i, a in enumerate(md) if wt5(a) == w] for w in range(5)]
        md1_w = [[i for i, a in enumerate(md1) if wt5(a) == w] for w in range(5)]
        tot_d = 0
        for Wl in range(5):
            unk_map = {}; n_unk = 0
            for j in range(21):
                for im in md_w[(I9_wts[j] + Wl) % 5]:
                    unk_map[(j, im)] = n_unk; n_unk += 1
            eq_off = []; n_eq = 0
            for s in range(20):
                eq_off.append(n_eq); n_eq += len(md1_w[(syz9_wts[s] + Wl) % 5])
            Eq = np.zeros((n_eq, n_unk), dtype=np.int64)
            for s in range(20):
                w_eq = (syz9_wts[s] + Wl) % 5
                idx_loc = {im1: ri for ri, im1 in enumerate(md1_w[w_eq])}
                base = eq_off[s]
                for i in range(4):
                    c_vec = syzs9[s, i * 21:(i + 1) * 21]
                    for j in np.nonzero(c_vec)[0]:
                        val = c_vec[j]
                        for im in md_w[(I9_wts[j] + Wl) % 5]:
                            mt2 = list(md[im]); mt2[i] += 1
                            Eq[base + idx_loc[idx_d1[tuple(mt2)]], unk_map[(j, im)]] = (
                                Eq[base + idx_loc[idx_d1[tuple(mt2)]], unk_map[(j, im)]] + val
                            ) % p
            tot_d += (n_unk - rank_mod_blas(Eq, p))
        v9_dims[d] = tot_d
    assert v9_dims == {-3: 0, 0: 1, 1: 5}
    print(f"  [p={p}] m=4 k=4 sharpness confirmed: rk(L(a))=19/20, dim V_{{-3}}=0, dim V_0=1, dim V_1=5>4 [{time.time()-t0:.2f}s]")


# =============================================================================
# BLOCK 2: Theorem 1 Algebraic Engine Checks (Legendre, Harmonics, 2-Point, Sigma_2)
# =============================================================================
def verify_block2_theorem1_engine():
    t0 = time.time()
    print("=== BLOCK 2: Theorem 1 Algebraic Engine (Legendre, Harmonics, 2-Point, Sigma_2) ===")

    expected_S = {4: 72, 6: 31200, 8: 23990400, 10: 29920181760}
    for k, exp_val in expected_S.items():
        m = k - 1
        S_val = sum(
            Fraction((-1) ** (j - 1) * math.comb(m, j) * math.factorial(2 * m - 2 * j),
                     (2 * j - 1) * math.factorial(m - 2 * j))
            for j in range(1, (m - 1) // 2 + 1)
        )
        assert S_val == exp_val and S_val > 0
    print(f"  Exact Legendre integral values S(4,6,8,10) = {list(expected_S.values())} PASSED!")

    for p in PRIMES:
        for d in (3, 4):
            for k in (2, 3, 4):
                mk, mkm2 = mons(d, k), mons(d, k - 2)
                ikm2 = {v: i for i, v in enumerate(mkm2)}
                Lap = np.zeros((len(mkm2), len(mk)), dtype=np.int64)
                for j, a in enumerate(mk):
                    for t in range(d):
                        if a[t] >= 2:
                            b = list(a); b[t] -= 2
                            Lap[ikm2[tuple(b)], j] = (Lap[ikm2[tuple(b)], j] + a[t] * (a[t] - 1)) % p
                Hk, _ = nullspace_mod_blas(Lap, p)
                mkm1, m2km1 = mons(d, k - 1), mons(d, 2 * k - 1)
                io = {v: i for i, v in enumerate(m2km1)}
                Pmat = np.zeros((len(Hk) * len(mkm1), len(m2km1)), dtype=np.int64)
                rr = 0
                for h in Hk:
                    nzh = np.nonzero(h)[0]
                    for a in mkm1:
                        for ih in nzh:
                            ms = tuple(mk[ih][t] + a[t] for t in range(d))
                            Pmat[rr, io[ms]] = (Pmat[rr, io[ms]] + h[ih]) % p
                        rr += 1
                assert rank_mod_blas(Pmat, p) == len(m2km1)
    print("  Harmonic Saturation S_{k-1}(C^d)*H_k(C^d) = S_{2k-1}(C^d) (d=3,4; k=2..4; p=10007,10009) PASSED!")

    for p in PRIMES:
        for k in (1, 3, 5):
            H3 = {}
            fk = math.factorial(k)
            for b in mons(3, k):
                c = fk
                for bi in b:
                    c = c * math.factorial(2 * bi) // math.factorial(bi)
                H3[(2 * b[0] + 1, 2 * b[1], 2 * b[2])] = c % p
            MH, mk1, _ = cat_matrix(H3, 3, k + 1, k)
            IH, rkH = nullspace_mod_blas(MH, p)
            assert rkH == len(mons(3, k))
            mk2 = mons(3, k + 2); ik2 = {v: i for i, v in enumerate(mk2)}
            S1I = np.zeros((3 * len(IH), len(mk2)), dtype=np.int64)
            rr = 0
            for h in IH:
                for i in range(3):
                    for ih in np.nonzero(h)[0]:
                        a = list(mk1[ih]); a[i] += 1
                        S1I[rr, ik2[tuple(a)]] = (S1I[rr, ik2[tuple(a)]] + h[ih]) % p
                    rr += 1
            assert rank_mod_blas(S1I, p) == len(mk2) - len(mons(3, k - 1))
        for k in (4, 6):
            H3 = {}
            fk = math.factorial(k)
            for b in mons(3, k):
                c = fk
                for bi in b:
                    c = c * math.factorial(2 * bi) // math.factorial(bi)
                H3[(2 * b[0] + 1, 2 * b[1], 2 * b[2])] = c % p
            H3[(k, k + 1, 0)] = (H3.get((k, k + 1, 0), 0) + 1) % p
            MH, mk1, _ = cat_matrix(H3, 3, k + 1, k)
            IH, rkH = nullspace_mod_blas(MH, p)
            assert rkH == len(mons(3, k))
            m2 = mons(3, 2); mk3 = mons(3, k + 3); ik3 = {v: i for i, v in enumerate(mk3)}
            S2I = np.zeros((len(m2) * len(IH), len(mk3)), dtype=np.int64)
            rr = 0
            for h in IH:
                nzh = np.nonzero(h)[0]
                for a2 in m2:
                    for ih in nzh:
                        ms = tuple(mk1[ih][t] + a2[t] for t in range(3))
                        S2I[rr, ik3[ms]] = (S2I[rr, ik3[ms]] + h[ih]) % p
                    rr += 1
            assert rank_mod_blas(S2I, p) == len(mk3) - len(mons(3, k - 2))
    print("  m=3 Near-Socle Base (odd k=1,3,5: S1*I_{k+1}=I_{k+2}; even k=4,6: S2*I_{k+1}=I_{k+3}) PASSED!")

    for p in PRIMES:
        rng = np.random.default_rng(2026 + p)
        for k in (3, 4):
            H4 = {a: int(rng.integers(1, p)) for a in mons(4, 2 * k + 1)}
            P0 = {a: int(rng.integers(1, p)) for a in mons(4, 2 * k - 1)}
            E_low = {}
            fk2 = math.factorial(k - 2)
            for b in mons(4, k - 2):
                c = fk2
                for bi in b:
                    c = c * math.factorial(2 * bi) // math.factorial(bi)
                E_low[(2 * b[0], 2 * b[1], 2 * b[2], 2 * b[3])] = c % p
            MH, mk1, mk = cat_matrix(H4, 4, k + 1, k)
            IH, rkH = nullspace_mod_blas(MH, p)
            assert rkH == len(mk)
            mkm2 = mons(4, k - 2); ikm2 = {v: i for i, v in enumerate(mkm2)}
            C_low = np.zeros((len(mkm2), len(mkm2)), dtype=np.int64)
            for j, a in enumerate(mkm2):
                for i, b in enumerate(mkm2):
                    C_low[i, j] = E_low.get(tuple(a[t] + b[t] for t in range(4)), 0)
            rhs = np.zeros((len(mkm2), 2), dtype=np.int64)
            rhs[ikm2[(k - 2, 0, 0, 0)], 0] = 1
            rhs[ikm2[(0, k - 2, 0, 0)], 1] = 1
            F12 = solve_int64(C_low, rhs, p)
            A11 = F12[ikm2[(k - 2, 0, 0, 0)], 0]; A12 = F12[ikm2[(0, k - 2, 0, 0)], 0]
            A21 = F12[ikm2[(k - 2, 0, 0, 0)], 1]; A22 = F12[ikm2[(0, k - 2, 0, 0)], 1]
            assert (A11 * A22 - A12 * A21) % p != 0
            m2k1 = mons(4, 2 * k + 1); i2k1 = {v: i for i, v in enumerate(m2k1)}
            nPhi = len(m2k1); nUnk = nPhi + 5
            Eq = np.zeros((len(IH) * len(mk), nUnk), dtype=np.int64)
            rr = 0
            for h in IH:
                nzh = np.nonzero(h)[0]
                dh1 = np.zeros(4, dtype=np.int64); dh2 = np.zeros(4, dtype=np.int64)
                for ih in nzh:
                    a = mk1[ih]; vh = h[ih]
                    for c_i in range(4):
                        if a[c_i] >= 1:
                            b = list(a); b[c_i] -= 1
                            if b[1] == 0 and b[2] == 0 and b[3] == 0:
                                dh1[c_i] = (dh1[c_i] + a[c_i] * vh) % p
                            if b[0] == 0 and b[2] == 0 and b[3] == 0:
                                dh2[c_i] = (dh2[c_i] + a[c_i] * vh) % p
                hp0 = [0, 0]
                for jp in range(2):
                    sv = 0
                    for ih in nzh:
                        a = mk1[ih]; vh = h[ih]
                        for jf in np.nonzero(F12[:, jp])[0]:
                            ms = tuple(a[t] + mkm2[jf][t] for t in range(4))
                            sv = (sv + vh * F12[jf, jp] * P0.get(ms, 0)) % p
                    hp0[jp] = sv
                for p_mon in mk:
                    for ih in nzh:
                        ms = tuple(mk1[ih][t] + p_mon[t] for t in range(4))
                        Eq[rr, i2k1[ms]] = (Eq[rr, i2k1[ms]] + h[ih]) % p
                    if p_mon == (k, 0, 0, 0):
                        Eq[rr, nPhi:nPhi + 4] = (-(A11 * dh1 + A12 * dh2)) % p
                        Eq[rr, nPhi + 4] = hp0[0]
                    elif p_mon == (0, k, 0, 0):
                        Eq[rr, nPhi:nPhi + 4] = (-(A21 * dh1 + A22 * dh2)) % p
                        Eq[rr, nPhi + 4] = hp0[1]
                    rr += 1
            rk_L = rank_mod_blas(Eq, p)
            assert nUnk - rk_L == 1, f"2-point system failed at p={p}, k={k}: ker={nUnk - rk_L}"
        print(f"  [p={p}] 2-Point Rank-2 System L(H; Q0, r_4^(2k-4), P0) PASSED: k=3 (124/124), k=4 (224/224)!")

    for p in PRIMES:
        rng6 = np.random.default_rng(42 + p)
        H5 = {v: int(rng6.integers(1, p)) for v in mons(5, 5)}
        K6 = {v: int(rng6.integers(1, p)) for v in mons(6, 3)}
        MH5, mH3, _ = cat_matrix(H5, 5, 3, 2)
        IH5, rkH5 = nullspace_mod_blas(MH5, p)
        assert rkH5 == 15
        MK6, mK2, mK1 = cat_matrix(K6, 6, 2, 1)
        IK6, rkK6 = nullspace_mod_blas(MK6, p)
        assert rkK6 == 6
        idxK1 = {v: i for i, v in enumerate(mK1)}
        mS3 = mons(6, 3); idxS3 = {v: i for i, v in enumerate(mS3)}
        rows = []
        for row in IK6:
            vec = np.zeros(len(mS3), dtype=np.int64)
            for j in np.nonzero(row)[0]:
                v = mK2[j]; vec[idxS3[v[:-1] + (v[-1] + 1,)]] = row[j]
            rows.append(vec)
        rhs_all = np.zeros((len(mK1), len(IH5)), dtype=np.int64)
        for hi, h_row in enumerate(IH5):
            sv = sum(int(h_row[j]) * K6.get(mH3[j] + (0,), 0) for j in np.nonzero(h_row)[0])
            rhs_all[idxK1[(0, 0, 0, 0, 0, 1)], hi] = (-sv) % p
        G_all = solve_int64(MK6, rhs_all, p).T
        for hi, h_row in enumerate(IH5):
            vec = np.zeros(len(mS3), dtype=np.int64)
            for j in np.nonzero(h_row)[0]:
                vec[idxS3[mH3[j] + (0,)]] = h_row[j]
            for j in np.nonzero(G_all[hi])[0]:
                v = mK2[j]; vec[idxS3[v[:-1] + (v[-1] + 1,)]] = (vec[idxS3[v[:-1] + (v[-1] + 1,)]] + G_all[hi, j]) % p
            rows.append(vec)
        Ilim = np.array(rows, dtype=np.int64)
        mS6 = mons(6, 6); idxS6 = {v: i for i, v in enumerate(mS6)}
        valid = [np.array([idxS6[tuple(ma[t] + mb[t] for t in range(6))] for mb in mS3], dtype=np.int64) for ma in mS3]
        L = len(Ilim)
        P_lim = np.zeros((L * (L + 1) // 2, len(mS6)), dtype=np.int64)
        rr = 0
        for i in range(L):
            cnt = L - i
            blk = np.zeros((cnt, len(mS6)), dtype=np.int64)
            for ia in np.nonzero(Ilim[i])[0]:
                blk[:, valid[ia]] += Ilim[i, ia] * Ilim[i:, :]
            P_lim[rr:rr + cnt] = blk % p
            rr += cnt
        rk_lim = rank_mod_blas(P_lim, p)
        assert len(mS6) - rk_lim == 6
    print(f"  Sigma_2-limit ideal I_lim at (6, 5) PASSED: rk(I_lim^2)=456/462 (codim 6/6) at p=10007,10009 [{time.time()-t0:.2f}s]")


# =============================================================================
# Fast Vectorized Weighted TNT Certificate Engine
# =============================================================================
def certify_tnt_weighted(n, k, weights, mod_m, p, seed=2026, int64_cross_check=False):
    """Bit-exact weighted TNT certification over F_p via base-B encoding."""
    t0 = time.time()
    out_deg = 2 * k + 2
    B = 1 << out_deg.bit_length()
    assert out_deg < B, f"Degree {out_deg} >= base {B}!"
    strides = np.array([B ** t for t in range(n - 1)], dtype=np.int64)

    def encode_arr(mon_list):
        if not mon_list:
            return np.zeros(0, dtype=np.int64)
        arr = np.array(mon_list, dtype=np.int64)[:, 1:]
        return arr @ strides

    def wt(a):
        return sum(weights[i] * a[i] for i in range(n)) % mod_m

    trans_wts = [w % mod_m for w in weights]
    assert len(set(trans_wts)) == n, "Variable weights must be distinct mod mod_m!"
    trans_set = set(trans_wts)

    rng = np.random.default_rng(seed)
    mF_all = [a for a in mons(n, 2 * k + 1) if wt(a) == 0]
    F_vals = rng.integers(1, p, size=len(mF_all), dtype=np.int64)
    lut_size = B ** (n - 1)
    F_lut = np.zeros(lut_size, dtype=np.int64)
    F_lut[encode_arr(mF_all)] = F_vals

    mk1_by_w = [[] for _ in range(mod_m)]
    for a in mons(n, k + 1):
        mk1_by_w[wt(a)].append(a)
    mk_by_w = [[] for _ in range(mod_m)]
    for a in mons(n, k):
        mk_by_w[wt(a)].append(a)
    m2k2_by_w = [[] for _ in range(mod_m)]
    for a in mons(n, out_deg):
        m2k2_by_w[wt(a)].append(a)

    I_by_w = []
    codes1_by_w = []
    for w in range(mod_m):
        m1 = mk1_by_w[w]
        m2 = mk_by_w[(-w) % mod_m]
        c1 = encode_arr(m1)
        c2 = encode_arr(m2)
        codes1_by_w.append(c1)
        if len(m2) == 0:
            I_by_w.append(np.eye(len(m1), dtype=np.int64))
            continue
        sum_codes = c2[:, None] + c1[None, :]
        M = F_lut[sum_codes]
        I_w, rk = nullspace_mod_blas(M, p)
        assert rk == len(m2), f"({n},{2*k+1}) p={p} not compressed at w={w}: {rk}/{len(m2)}"
        I_by_w.append(I_w)

    rng_sub = np.random.default_rng(seed + 999)
    codims = []
    out_lut = np.full(lut_size, -1, dtype=np.int64)
    for W in range(mod_m):
        m_out = m2k2_by_w[W]
        D_out = len(m_out)
        exp_codim = 1 if W in trans_set else 0
        c_out = encode_arr(m_out)
        out_lut[c_out] = np.arange(D_out, dtype=np.int64)

        wpairs = [(w1, (W - w1) % mod_m) for w1 in range(mod_m) if (W - w1) % mod_m >= w1]
        counts = []
        for w1, w2 in wpairs:
            L1, L2 = len(I_by_w[w1]), len(I_by_w[w2])
            counts.append(L1 * (L1 + 1) // 2 if w1 == w2 else L1 * L2)
        tot_avail = sum(counts)
        target_rows = D_out + 24

        blocks = []
        for (w1, w2), cnt_avail in zip(wpairs, counts):
            if cnt_avail == 0:
                continue
            I1, I2 = I_by_w[w1], I_by_w[w2]
            c1, c2 = codes1_by_w[w1], codes1_by_w[w2]
            L1, L2 = len(I1), len(I2)
            valid = out_lut[c1[:, None] + c2[None, :]]
            assert len(c1) * (p - 1) ** 2 < (1 << 62)

            if tot_avail <= target_rows + 120:
                if w1 == w2:
                    Pblk = np.zeros((L1 * (L1 + 1) // 2, D_out), dtype=np.int64)
                    rr = 0
                    for i in range(L1):
                        cnt = L1 - i
                        blk = np.zeros((cnt, D_out), dtype=np.int64)
                        for ia in np.nonzero(I1[i])[0]:
                            blk[:, valid[ia]] += I1[i, ia] * I1[i:, :]
                        Pblk[rr:rr + cnt] = blk % p
                        rr += cnt
                else:
                    Pblk = np.zeros((L1 * L2, D_out), dtype=np.int64)
                    rr = 0
                    for i in range(L1):
                        blk = np.zeros((L2, D_out), dtype=np.int64)
                        for ia in np.nonzero(I1[i])[0]:
                            blk[:, valid[ia]] += I1[i, ia] * I2
                        Pblk[rr:rr + L2] = blk % p
                        rr += L2
                blocks.append(Pblk)
            else:
                n_sample = max(4, int(round(target_rows * cnt_avail / tot_avail)) + 6)
                U = (rng_sub.integers(0, p, size=(n_sample, L1), dtype=np.int64) @ I1) % p
                V = (rng_sub.integers(0, p, size=(n_sample, L2), dtype=np.int64) @ I2) % p
                Pblk = np.zeros((n_sample, D_out), dtype=np.int64)
                for ia in range(len(c1)):
                    Pblk[:, valid[ia]] += U[:, ia:ia + 1] * V
                blocks.append(Pblk % p)
        Psub = np.vstack(blocks)
        rk = rank_mod_blas(Psub, p)
        if int64_cross_check and W == 0:
            assert rank_int64(Psub, p) == rk
        assert rk == D_out - exp_codim, f"({n},{2*k+1}) p={p} W={W}: rk={rk}, expected {D_out - exp_codim}"
        codims.append(D_out - rk)
        out_lut[c_out] = -1
    assert sum(codims) == n
    return codims, time.time() - t0


# =============================================================================
# BLOCKS 3, 4, 5: Dual-Prime TNT Certificates for (7,5), (5,5..13), (4,15..25)
# =============================================================================
def verify_blocks345_tnt():
    t0 = time.time()
    print("=== BLOCK 3: (7, 3) Exception Confirmation & (7, 5) Bypass Certificate ===")
    for p in PRIMES:
        rng7 = np.random.default_rng(73 + p)
        F73 = {a: int(rng7.integers(1, p)) for a in mons(7, 3)}
        M73, m2_7, _ = cat_matrix(F73, 7, 2, 1)
        I73, rk73 = nullspace_mod_blas(M73, p)
        assert rk73 == 7 and len(I73) == 21
        m4_7 = mons(7, 4); idx4_7 = {v: i for i, v in enumerate(m4_7)}
        P73 = np.zeros((21 * 22 // 2, len(m4_7)), dtype=np.int64)
        rr = 0
        for i in range(21):
            nzi = np.nonzero(I73[i])[0]
            for j in range(i, 21):
                nzj = np.nonzero(I73[j])[0]
                for ia in nzi:
                    for ib in nzj:
                        ms = tuple(m2_7[ia][t] + m2_7[ib][t] for t in range(7))
                        P73[rr, idx4_7[ms]] = (P73[rr, idx4_7[ms]] + I73[i, ia] * I73[j, ib]) % p
                rr += 1
        codim_73 = len(m4_7) - rank_mod_blas(P73, p)
        assert codim_73 == 8, f"Expected codim 8 at (7,3), got {codim_73}"
        codims75, dt75 = certify_tnt_weighted(7, 2, list(range(7)), 7, p, seed=2026, int64_cross_check=True)
        assert codims75 == [1] * 7
        print(f"  [p={p}] (7, 3) codim = {codim_73} (> 7, NO TNT); (7, 5) PASSED codims={codims75} (sum 7/7) [{dt75:.2f}s]")

    print("=== BLOCK 4: Five n = 5 Base Certificates (j = 5, 7, 9, 11, 13) at p=10007, 10009 ===")
    for k in (2, 3, 4, 5, 6):
        dts = []
        for p in PRIMES:
            codims, dt = certify_tnt_weighted(5, k, [0, 1, 2, 3, 4], 5, p, seed=2026, int64_cross_check=(k == 2))
            assert codims == [1, 1, 1, 1, 1]
            dts.append(f"{dt:.2f}s")
        print(f"  Base (5, {2*k+1:2d}) PASSED at p=10007, 10009: codims=[1,1,1,1,1] (5/5) [{', '.join(dts)}]")

    print("=== BLOCK 5: Six n = 4 Base Certificates (j = 15..25) via mod-11 Base-32 Engine ===")
    exp_mod11 = [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0]
    for k in (7, 8, 9, 10, 11, 12):
        dts = []
        for p in PRIMES:
            codims, dt = certify_tnt_weighted(4, k, [0, 1, 3, 7], 11, p, seed=2026, int64_cross_check=(k == 7))
            assert codims == exp_mod11
            dts.append(f"{dt:.2f}s")
        d_comp = 2 * math.comb(4 + k, k)
        print(f"  Base (4, {2*k+1:2d}) (d={d_comp:4d}) PASSED at p=10007, 10009: codims={exp_mod11} (4/4) [{', '.join(dts)}]")
    print(f"  Blocks 3-5 total time: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    t_all = time.time()
    verify_block1_hcyc45()
    verify_block2_theorem1_engine()
    verify_blocks345_tnt()
    print(f"\nALL CONJECTURE 6.30 DUAL-PRIME (p=10007, 10009) ASSERTIONS PASSED BIT-EXACTLY IN {time.time() - t_all:.2f}s!")
