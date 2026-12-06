"""
Bit-exact dual-prime finite-field and 5-adic verification suite for
Information Composition Release 004:
  "Generically nonreduced components of Gorenstein Hilbert schemes
   in dimension four and above"

Verifies at TWO independent primes (p = 10007 and p = 10009), using exact blocked
float64 BLAS Gaussian elimination and matrix multiplication (with runtime
exact-integer guard K*(p-1)^2 < 2^52) cross-checked against pure int64 Gaussian
elimination on sample blocks:

  Block 1 (Theorem 1(a) — Compressed Degree-13 Component in Hilb_{420}^{Gor}(A^4)):
    Deterministic small-integer Z/3Z-weighted form F_{13} in R_{13}(Z^4)[0] (wt = (0,0,1,2) mod 3).
    Certifies:
      - rk(Cat_6(F_{13})) = 84/84 (compressed, dim I_7 = 36 split [12, 12, 12]);
      - S_{d-7} * I_7 = I_d for every 8 <= d <= 14 (I = (I_7));
      - rk(Sym^2(I_7) -> S_{14}) = 666/666 (injective), dim W_{10} = 10 split [6, 2, 2];
      - rk(S_1 * I_7^2 -> S_{15}) = 816/816 ((I^2)_{>=15} = S_{>=15}, Hom_{<=-2} = 0);
      - Obstruction differential L_W has full column rank 2832/2832 (ker = [0, 0, 0]);
      - All 40/40 cross-translation gauge checks mu_2(W_{10}, R_1 * F_{13}) = 0 and
        10/10 pure translation checks mu_2(R_1 * F_{13}, R_1 * F_{13}) = 0 pass identically;
      - rk(mu_2) = [25, 15, 15], sum = 55/55 = dim Sym^2(W_{10}) (injective at degree 2).

  Block 2 (Theorem 2 & Corollary 2 — Quartic Component G^{prin}_{(1,7,20,7,1)} in Hilb_{36}^{Gor}(A^7)):
    Deterministic integer Z/7Z-weighted K_8 and F_4.
    Certifies:
      - rk(K_8) = 8/8 and all 11 prerequisite ranks achieving exact Q-upper bounds;
      - All 245/245 cross-translation gauge checks mu_2(W_{35}, R_1 * F_4) = 0 and
        28/28 pure translation checks pass identically;
      - rk(mu_2) = 251 ([35, 36, 36, 36, 36, 36, 36]), dim E_3 = 127 ([19, 18, 18, 18, 18, 18, 18]);
      - rk(H @ M_{w4}) = [635]*7 => J_4 = Sym^4(W_{35}^vee) => V(mu_2) = empty in P^{34};
      - Corollary 2 Terracini dominance: rk(dSigma_8 -> Sym^2(K_8)^vee) = 36/36 and
        rk(Cat_2(F_4 + sum_{i=1}^8 l_i^{(4)})) = 28/28.

  Block 3 (Theorem 3 — Smoothable Intersections L_{6,4} cap R_{35}(A^6) & L_{7,4} cap R_{44}(A^7)):
    Explicit 4-orbit mod-5 witnesses (21 and 28 vectors summing to diagonal cubics),
    verifying pairwise distinctness, Phi_n == 0 mod 5, rk(B) = M, rk(D Phi_n) = binom(n+2, 3),
    plus explicit 5-adic Newton-Hensel lifting to exact solutions modulo 5^4 = 625.
"""
import time
import numpy as np
from itertools import combinations_with_replacement

PRIMES = (10007, 10009)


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


# =============================================================================
# Exact Linear Algebra over F_p: Pure int64 & Exact-Checked Blocked Float64 BLAS
# =============================================================================
def matmul_mod_blas(A, B, p):
    """Exact matrix product (A @ B) % p via float64 BLAS with exact-integer guard K*(p-1)^2 < 2^52."""
    K = A.shape[1]
    assert K * (p - 1) ** 2 < (1 << 52), "Exact float64 matmul integer bound violated!"
    Af = np.asarray(A, dtype=np.float64) % p
    Bf = np.asarray(B, dtype=np.float64) % p
    return (np.rint(Af @ Bf).astype(np.int64)) % p


def rref_int64(A, p):
    """Pure int64 exact Gaussian elimination (upper echelon) over F_p."""
    M = np.array(A, dtype=np.int64) % p
    m, n = M.shape
    r = 0
    pivs = []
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
        pivs.append(c)
        r += 1
    return M, r, pivs


def rank_int64(A, p):
    M = np.array(A, dtype=np.int64) % p
    if M.shape[0] > M.shape[1]:
        M = M.T.copy()
    _, r, _ = rref_int64(M, p)
    return r


def solve_int64(A, B, p):
    """Solve A @ X = B mod p using pure int64 arithmetic with residual verification."""
    m, k = A.shape
    Aug = np.hstack([np.array(A, dtype=np.int64) % p, np.array(B, dtype=np.int64) % p])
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
    assert np.all(Aug[r:, k:] % p == 0), "Inconsistent linear system mod p!"
    X = np.zeros((k, B.shape[1]), dtype=np.int64)
    for row, pc in enumerate(pivs):
        X[pc] = Aug[row, k:] % p
    assert np.all(matmul_mod_blas(A, X, p) == (np.asarray(B, dtype=np.int64) % p))
    return X


def echelon_blas(A, p, blk=64):
    """Exact blocked row-echelon over F_p: pure int64 panel elimination + exact-guarded float64 BLAS DGEMM."""
    assert blk * (p - 1) ** 2 < (1 << 52), "Exact float64 integer bound violated!"
    M = (np.array(A, dtype=np.int64) % p).astype(np.float64)
    m, n = M.shape
    r = 0
    c = 0
    pivs = []
    while r < m and c < n:
        r0 = r
        c1 = min(c + blk, n)
        panel_piv = []
        # Panel elimination in pure int64 (exact & fast, avoids float64 fmod)
        P = M[r0:, c:c1].astype(np.int64)
        L_int = np.zeros((m - r0, c1 - c), dtype=np.int64)
        swaps = []
        for col_off in range(c1 - c):
            rp = r - r0
            if r >= m:
                break
            nz = np.nonzero(P[rp:, col_off])[0]
            if len(nz) == 0:
                continue
            ip = rp + int(nz[0])
            if ip != rp:
                P[[rp, ip]] = P[[ip, rp]]
                if rp > 0:
                    L_int[[rp, ip], :len(panel_piv)] = L_int[[ip, rp], :len(panel_piv)]
                swaps.append((r, r0 + ip))
            inv = inv_mod(P[rp, col_off], p)
            P[rp, col_off:] = (P[rp, col_off:] * inv) % p
            k_idx = len(panel_piv)
            if rp + 1 < m - r0:
                fac = P[rp + 1:, col_off].copy()
                L_int[rp + 1:, k_idx] = fac
                if len(nz) > 1:
                    if len(nz) < (m - r) // 2:
                        nz2 = np.nonzero(fac)[0]
                        P[rp + 1 + nz2, col_off:] = (P[rp + 1 + nz2, col_off:] - fac[nz2, None] * P[rp, col_off:]) % p
                    else:
                        P[rp + 1:, col_off:] = (P[rp + 1:, col_off:] - fac[:, None] * P[rp, col_off:]) % p
            panel_piv.append((c + col_off, inv))
            pivs.append(c + col_off)
            r += 1
        M[r0:, c:c1] = P
        k_piv = len(panel_piv)
        if k_piv > 0 and c1 < n:
            for r_a, r_b in swaps:
                M[[r_a, r_b], c1:] = M[[r_b, r_a], c1:]
            T = np.eye(k_piv, dtype=np.int64)
            for j in range(k_piv):
                T[j, :j + 1] = (T[j, :j + 1] * panel_piv[j][1]) % p
                if j + 1 < k_piv:
                    T[j + 1:, :j + 1] = (T[j + 1:, :j + 1] - L_int[j + 1:k_piv, j:j + 1] * T[j:j + 1, :j + 1]) % p
            prod_piv = T.astype(np.float64) @ M[r0:r, c1:]
            M[r0:r, c1:] = (np.rint(prod_piv).astype(np.int64) % p).astype(np.float64)
            if r < m:
                upd = M[r:, c1:] - L_int[k_piv:, :k_piv].astype(np.float64) @ M[r0:r, c1:]
                M[r:, c1:] = (np.rint(upd).astype(np.int64) % p).astype(np.float64)
        c = c1
    return M, r, pivs


def rank_blas(A, p, blk=64):
    M = np.asarray(A, dtype=np.int64) % p
    if M.size == 0:
        return 0
    if M.shape[0] > M.shape[1]:
        M = M.T.copy()
    _, r, _ = echelon_blas(M, p, blk=blk)
    return r


def rowbasis_blas(A, p, blk=64):
    M, r, _ = echelon_blas(A, p, blk=blk)
    return M[:r].astype(np.int64) % p


def nullspace_blas(A, p, blk=64):
    """Exact right nullspace over F_p via blocked BLAS with exact residual verification."""
    M, r, pivs = echelon_blas(A, p, blk=blk)
    m, n = M.shape
    piv_set = set(pivs)
    free = [j for j in range(n) if j not in piv_set]
    if not free:
        return np.zeros((0, n), dtype=np.int64)
    U = M[:r, pivs].astype(np.int64)
    F = (-M[:r, free].astype(np.int64)) % p
    for row in range(r - 1, 0, -1):
        fac = U[:row, row]
        nz = np.nonzero(fac)[0]
        if len(nz):
            F[nz] = (F[nz] - fac[nz, None] * F[row]) % p
    ns = np.zeros((len(free), n), dtype=np.int64)
    for k, fc in enumerate(free):
        ns[k, fc] = 1
    ns[:, pivs] = F.T % p
    assert np.all(matmul_mod_blas(A, ns.T, p) == 0), "Nullspace check failed!"
    return ns


def cat_matrix(F_vec, m_F, n, m1, m2):
    idxF = {v: i for i, v in enumerate(m_F)}
    M = np.zeros((len(m2), len(m1)), dtype=np.int64)
    for j, a in enumerate(m1):
        for i, b in enumerate(m2):
            M[i, j] = F_vec[idxF[tuple(a[t] + b[t] for t in range(n))]]
    return M


# =============================================================================
# BLOCK 1: Theorem 1(a) — Sharp Fourfold Boundary (n = 4, j = 13, d = 420)
# =============================================================================
def verify_block1_fourfold_deg13(primes=PRIMES):
    t0 = time.time()
    print("=== BLOCK 1: Theorem 1(a) -- Compressed Degree-13 Gorenstein Component in Hilb_{420}^{Gor}(A^4) ===")
    n = 4
    wts_var = (0, 0, 1, 2)
    wt = lambda a: (a[2] + 2 * a[3]) % 3

    M_deg = {d: mons(n, d) for d in range(1, 16)}
    IDX_deg = {d: {v: i for i, v in enumerate(M_deg[d])} for d in range(1, 16)}
    BYW_deg = {d: [[i for i, a in enumerate(M_deg[d]) if wt(a) == w] for w in range(3)] for d in range(1, 16)}

    # Deterministic small-integer weight-0 witness F_{13} in R_{13}(Z^4)[0] (same Z-form for both primes)
    rng_f = np.random.default_rng(202613)
    w0_13 = BYW_deg[13][0]
    F13_int = np.zeros(len(M_deg[13]), dtype=np.int64)
    F13_int[w0_13] = rng_f.integers(1, 20, size=len(w0_13), dtype=np.int64)

    # Precompute multiplication and contraction index maps once
    mul_x_map = {}
    for d in range(8, 16):
        idx_d_loc = [{col: j for j, col in enumerate(BYW_deg[d][W])} for W in range(3)]
        for W in range(3):
            for i in range(4):
                w_prev = (W - wts_var[i]) % 3
                cols_prev = BYW_deg[d - 1][w_prev]
                mul_x_map[(d, W, i)] = np.array(
                    [idx_d_loc[W][IDX_deg[d][tuple(M_deg[d - 1][c][t] + (1 if t == i else 0) for t in range(4))]]
                     for c in cols_prev],
                    dtype=np.int64,
                )

    mul_77_map = {}
    for W in range(3):
        idx14_loc = {col: j for j, col in enumerate(BYW_deg[14][W])}
        for w1 in range(3):
            w2 = (W - w1) % 3
            if w2 < w1:
                continue
            m1_list = [M_deg[7][c] for c in BYW_deg[7][w1]]
            m2_list = [M_deg[7][c] for c in BYW_deg[7][w2]]
            mul_77_map[(W, w1, w2)] = [
                np.array([idx14_loc[IDX_deg[14][tuple(ma[t] + mb[t] for t in range(4))]] for mb in m2_list], dtype=np.int64)
                for ma in m1_list
            ]

    pair_6_8 = np.array(
        [[IDX_deg[14][tuple(a[t] + b[t] for t in range(4))] for b in M_deg[8]] for a in M_deg[6]],
        dtype=np.int64,
    )
    pair_7_7 = np.array(
        [[IDX_deg[14][tuple(a[t] + b[t] for t in range(4))] for b in M_deg[7]] for a in M_deg[7]],
        dtype=np.int64,
    )
    # Precompute S_7[wb] + R_8[w_out] -> local index in R_{15}[W]
    pair_7_8_loc = {}
    for W in range(3):
        idx15_loc = {col: j for j, col in enumerate(BYW_deg[15][W])}
        for wb in range(3):
            w_out = (W - wb) % 3
            m7w = [M_deg[7][c] for c in BYW_deg[7][wb]]
            m8w = [M_deg[8][c] for c in BYW_deg[8][w_out]]
            pair_7_8_loc[(W, wb)] = np.array(
                [[idx15_loc[IDX_deg[15][tuple(ma[t] + mb[t] for t in range(4))]] for ma in m7w] for mb in m8w],
                dtype=np.int64,
            )  # shape (|R_8[w_out]|, |S_7[wb]|)

    for p in primes:
        tp = time.time()
        F13 = F13_int % p

        # 1. Compressed check: Cat_6(F13): S_7 -> R_6 (rk = 30 + 27 + 27 = 84)
        I7_by_w = []
        rk_cat6 = 0
        for w in range(3):
            cols7 = BYW_deg[7][w]
            rows6 = BYW_deg[6][(-w) % 3]
            M6 = cat_matrix(F13, M_deg[13], n, [M_deg[7][c] for c in cols7], [M_deg[6][r] for r in rows6])
            rk_w = rank_blas(M6, p)
            assert rk_w == len(rows6)
            rk_cat6 += rk_w
            Iw = nullspace_blas(M6, p)
            assert len(Iw) == 12
            I7_by_w.append(Iw)
        assert rk_cat6 == 84

        I7_full = np.zeros((36, len(M_deg[7])), dtype=np.int64)
        I7_wts = []
        I7_loc_rows = []
        rr = 0
        for w in range(3):
            cols7 = BYW_deg[7][w]
            for row in I7_by_w[w]:
                I7_full[rr, cols7] = row
                I7_wts.append(w)
                I7_loc_rows.append(row)
                rr += 1

        # 2. Check S_{d-7} * I_7 = I_d for EVERY 8 <= d <= 14 (I = (I_7))
        cur_I = [I7_by_w[w].copy() for w in range(3)]
        expected_I_dims = {8: 109, 9: 185, 10: 266, 11: 354, 12: 451, 13: 559, 14: 680}
        gen_dims = []
        for d in range(8, 15):
            next_I = []
            tot_d = 0
            for W in range(3):
                D_W = len(BYW_deg[d][W])
                exp_w = D_W - (len(BYW_deg[13 - d][(-W) % 3]) if d <= 12 else (1 if (d == 13 and W == 0) else 0))
                blks = []
                for i in range(4):
                    w_prev = (W - wts_var[i]) % 3
                    src = cur_I[w_prev]
                    B = np.zeros((len(src), D_W), dtype=np.int64)
                    B[:, mul_x_map[(d, W, i)]] = src
                    blks.append(B)
                basis_W = rowbasis_blas(np.vstack(blks), p)
                assert len(basis_W) == exp_w
                next_I.append(basis_W)
                tot_d += len(basis_W)
            assert tot_d == expected_I_dims[d]
            gen_dims.append(tot_d)
            cur_I = next_I

        # 3. Check Sym^2(I_7) -> S_{14} is injective (rk = 666/666)
        I7sq_by_W = []
        rk_sym2 = 0
        for W in range(3):
            D14 = len(BYW_deg[14][W])
            blks = []
            for w1 in range(3):
                w2 = (W - w1) % 3
                if w2 < w1:
                    continue
                I1, I2 = I7_by_w[w1], I7_by_w[w2]
                vmap = mul_77_map[(W, w1, w2)]
                L1, L2 = len(I1), len(I2)
                if w1 == w2:
                    Pblk = np.zeros((L1 * (L1 + 1) // 2, D14), dtype=np.int64)
                    idx_r = 0
                    for i in range(L1):
                        cnt = L1 - i
                        bm = np.zeros((cnt, D14), dtype=np.int64)
                        for ia in np.nonzero(I1[i])[0]:
                            bm[:, vmap[ia]] = (bm[:, vmap[ia]] + I1[i, ia] * I1[i:, :]) % p
                        Pblk[idx_r:idx_r + cnt] = bm
                        idx_r += cnt
                else:
                    Pblk = np.zeros((L1 * L2, D14), dtype=np.int64)
                    idx_r = 0
                    for i in range(L1):
                        bm = np.zeros((L2, D14), dtype=np.int64)
                        for ia in np.nonzero(I1[i])[0]:
                            bm[:, vmap[ia]] = (bm[:, vmap[ia]] + I1[i, ia] * I2) % p
                        Pblk[idx_r:idx_r + L2] = bm
                        idx_r += L2
                blks.append(Pblk)
            M_sym = np.vstack(blks)
            rk_w = rank_blas(M_sym, p)
            assert rk_w == 222
            rk_sym2 += rk_w
            I7sq_by_W.append(M_sym)
        assert rk_sym2 == 666

        # 4. Check S_1 * I_7^2 = S_{15} (rk = 816/816) => (I^2)_{>=15} = S_{>=15}
        rk_s15 = 0
        for W in range(3):
            D15 = len(BYW_deg[15][W])
            blks = []
            for i in range(4):
                w_prev = (W - wts_var[i]) % 3
                src = I7sq_by_W[w_prev]
                B = np.zeros((len(src), D15), dtype=np.int64)
                B[:, mul_x_map[(15, W, i)]] = src
                blks.append(B)
            rk_w = rank_blas(np.vstack(blks), p)
            assert rk_w == D15
            rk_s15 += rk_w
        assert rk_s15 == 816

        # 5. Build R_1 * F_{13} (4 vectors) and W_{10} (weights [6, 2, 2])
        trans_vecs = []
        trans_wts = list(wts_var)
        for i in range(4):
            v = np.zeros(len(M_deg[14]), dtype=np.int64)
            for j in w0_13:
                b = M_deg[13][j]
                nb = list(b)
                nb[i] += 1
                v[IDX_deg[14][tuple(nb)]] = (v[IDX_deg[14][tuple(nb)]] + (b[i] + 1) * F13[j]) % p
            trans_vecs.append(v)

        W10_vecs, W10_wts = [], []
        exp_W10 = [6, 2, 2]
        for w in range(3):
            cols14 = BYW_deg[14][w]
            W_full = nullspace_blas(I7sq_by_W[w], p)
            t_in_w = [trans_vecs[i][cols14] for i in range(4) if trans_wts[i] == w]
            for tv in t_in_w:
                assert np.all((I7sq_by_W[w] @ tv) % p == 0)
            cur = np.array(t_in_w, dtype=np.int64)
            rk_c = rank_blas(cur, p)
            assert rk_c == len(t_in_w)
            picked = 0
            for row in W_full:
                cand = np.vstack([cur, row[None, :]])
                if rank_blas(cand, p) > rk_c:
                    full = np.zeros(len(M_deg[14]), dtype=np.int64)
                    full[cols14] = row
                    W10_vecs.append(full)
                    W10_wts.append(w)
                    cur = cand
                    rk_c += 1
                    picked += 1
                    if picked == exp_W10[w]:
                        break
            assert picked == exp_W10[w]
        W10 = np.array(W10_vecs, dtype=np.int64)
        all_G = np.vstack([W10, np.array(trans_vecs, dtype=np.int64)])  # 14 x 680

        # 6. Compute c_b^{(1,6)}(G) in S_6 via Cat_7(F13) @ c_b^{(1,6)} = -(c_b o G)
        Cat7_by_w = [
            cat_matrix(F13, M_deg[13], n, [M_deg[6][c] for c in BYW_deg[6][ws]], [M_deg[7][r] for r in BYW_deg[7][(-ws) % 3]])
            for ws in range(3)
        ]
        C16 = np.zeros((36, 14, len(M_deg[6])), dtype=np.int64)
        for ws in range(3):
            cols6 = BYW_deg[6][ws]
            rows7 = BYW_deg[7][(-ws) % 3]
            bg_list = [
                (b, g)
                for b in range(36)
                for g in range(14)
                if (I7_wts[b] - (W10_wts[g] if g < 10 else trans_wts[g - 10])) % 3 == ws
            ]
            rhs_blk = np.zeros((len(rows7), len(bg_list)), dtype=np.int64)
            for col_k, (b, g) in enumerate(bg_list):
                nz_b = np.nonzero(I7_full[b])[0]
                rhs_blk[:, col_k] = (-(I7_full[b, nz_b] @ all_G[g, pair_7_7[np.ix_(nz_b, rows7)]])) % p
            sol = solve_int64(Cat7_by_w[ws], rhs_blk, p)
            for col_k, (b, g) in enumerate(bg_list):
                C16[b, g, cols6] = sol[:, col_k]

        # 7. Certify L_W full column rank (2832/2832), 40+10=50/50 gauge checks, and rk(mu_2)=55/55
        Cat8_by_w = [
            cat_matrix(F13, M_deg[13], n, [M_deg[5][c] for c in BYW_deg[5][ws]], [M_deg[8][r] for r in BYW_deg[8][(-ws) % 3]])
            for ws in range(3)
        ]
        G_68_by_wout = [all_G[:, pair_6_8[:, BYW_deg[8][w_out]]].astype(np.float64) for w_out in range(3)]
        C16_f = C16.astype(np.float64)

        L_ranks, mu2_ranks = [], []
        tot_rows_L = 0
        cross_cnt = 0
        trans_cnt = 0

        for W in range(3):
            nH15 = len(BYW_deg[15][W])
            c5_offsets = [nH15]
            for b in range(36):
                c5_offsets.append(c5_offsets[-1] + len(BYW_deg[5][(I7_wts[b] - W) % 3]))
            nUnk = c5_offsets[-1]

            row_blocks = []
            eq_b = []
            cur_r = 0
            for b in range(36):
                wb = I7_wts[b]
                w_out = (W - wb) % 3
                ws5 = (wb - W) % 3
                n_out = len(BYW_deg[8][w_out])
                blk = np.zeros((n_out, nUnk), dtype=np.int64)
                p78 = pair_7_8_loc[(W, wb)]
                row_c = I7_loc_rows[b]
                nz_loc = np.nonzero(row_c)[0]
                for ia in nz_loc:
                    blk[np.arange(n_out), p78[:, ia]] = (blk[np.arange(n_out), p78[:, ia]] + row_c[ia]) % p
                blk[:, c5_offsets[b]:c5_offsets[b + 1]] = Cat8_by_w[ws5]
                row_blocks.append(blk)
                eq_b.append((cur_r, cur_r + n_out, w_out))
                cur_r += n_out

            L_W = np.vstack(row_blocks)
            tot_rows_L += cur_r

            pairs_W10 = [(u, v) for u in range(10) for v in range(u, 10) if (W10_wts[u] + W10_wts[v]) % 3 == W]
            pairs_cross = [(u, 10 + i) for u in range(10) for i in range(4) if (W10_wts[u] + trans_wts[i]) % 3 == W]
            pairs_trans = [(10 + i, 10 + j) for i in range(4) for j in range(i, 4) if (trans_wts[i] + trans_wts[j]) % 3 == W]
            cross_cnt += len(pairs_cross)
            trans_cnt += len(pairs_trans)
            gauge_pairs = pairs_cross + pairs_trans
            all_pairs = gauge_pairs + pairs_W10
            is_diag_sym = [False] * len(pairs_cross) + [True] * (len(pairs_trans) + len(pairs_W10))

            RHS_all = np.zeros((cur_r, len(all_pairs)), dtype=np.int64)
            assert len(M_deg[6]) * (p - 1) ** 2 < (1 << 52)
            for b in range(36):
                r0, r1, w_out = eq_b[b]
                G_sl = G_68_by_wout[w_out]
                Cb = C16_f[b]
                M_uv = np.rint(np.einsum('um,vmk->uvk', Cb, G_sl)).astype(np.int64) % p
                for kp, ((u, v), sym_d) in enumerate(zip(all_pairs, is_diag_sym)):
                    val = M_uv[u, v]
                    if (not sym_d) or (u != v):
                        val = (val + M_uv[v, u]) % p
                    RHS_all[r0:r1, kp] = (-val) % p

            Aug = np.hstack([L_W, RHS_all])
            _, rk_tot, pivs = echelon_blas(Aug, p, blk=64)
            n_g = len(gauge_pairs)
            n_w = len(pairs_W10)
            piv_L = [c for c in pivs if c < nUnk]
            piv_g = [c for c in pivs if nUnk <= c < nUnk + n_g]
            piv_w = [c for c in pivs if c >= nUnk + n_g]

            assert len(piv_L) == nUnk
            assert len(piv_g) == 0
            assert len(piv_w) == n_w

            # Pure int64 cross-check on sample blocks (Cat_7 and Sym^2(I_7)[1])
            if p == primes[0] and W == 1:
                assert rank_int64(I7sq_by_W[1], p) == 222
                assert rank_int64(Cat7_by_w[0], p) == len(BYW_deg[6][0])

            L_ranks.append(nUnk)
            mu2_ranks.append(len(piv_w))

        assert tot_rows_L == 5940 and L_ranks == [948, 942, 942] and sum(L_ranks) == 2832
        assert cross_cnt == 40 and trans_cnt == 10
        assert mu2_ranks == [25, 15, 15] and sum(mu2_ranks) == 55
        print(f"  [p={p}] PASSED [{time.time()-tp:.2f}s]: Cat6=84/84, I_8..14={gen_dims}, Sym2(I7)=666/666, "
              f"S1*I7^2=816/816, L={L_ranks} (sum 2832/2832, Obs=3108), gauge 40+10=50/50 ZERO, rk(mu_2)={mu2_ranks} (55/55 INJECTIVE)")
    print(f"  Block 1 TOTAL (dual-prime + int64 cross-check): {time.time()-t0:.2f}s\n")


# =============================================================================
# BLOCK 2: Theorem 2 & Corollary 2 — Quartic Component in Hilb_{36}^{Gor}(A^7)
# =============================================================================
def verify_block2_quartic_sevenfold(primes=PRIMES):
    t0 = time.time()
    print("=== BLOCK 2: Theorem 2 & Cor. 2 -- Quartic Component G^{prin}_{(1,7,20,7,1)} in Hilb_{36}^{Gor}(A^7) ===")
    n = 7
    wt = lambda a: sum(i * a[i] for i in range(n)) % n
    m1, m2, m3, m4, m5, m6 = [mons(n, d) for d in range(1, 7)]
    idx2 = {v: i for i, v in enumerate(m2)}
    idx3 = {v: i for i, v in enumerate(m3)}
    idx4 = {v: i for i, v in enumerate(m4)}
    idx5 = {v: i for i, v in enumerate(m5)}
    idx6 = {v: i for i, v in enumerate(m6)}

    m3_by_w = [[i for i, a in enumerate(m3) if wt(a) == w] for w in range(n)]
    m4_by_w = [[i for i, a in enumerate(m4) if wt(a) == w] for w in range(n)]
    m5_by_w = [[i for i, a in enumerate(m5) if wt(a) == w] for w in range(n)]
    m6_by_w = [[i for i, a in enumerate(m6) if wt(a) == w] for w in range(n)]

    # Deterministic Z-matrix K_8 (2 quadrics of weight 0, 1 of each weight 1..6)
    rng = np.random.default_rng(2026)
    K8_rows, K8_wts = [], []
    for w in range(n):
        cols_w = [i for i, a in enumerate(m2) if wt(a) == w]
        for _ in range(2 if w == 0 else 1):
            row = np.zeros(len(m2), dtype=np.int64)
            row[cols_w] = rng.integers(1, 20, size=len(cols_w))
            K8_rows.append(row)
            K8_wts.append(w)
    K8_int = np.array(K8_rows, dtype=np.int64)

    pair_14 = np.array([[idx5[tuple(a[t] + b[t] for t in range(n))] for b in m4] for a in m1], dtype=np.int64)
    pair_23 = np.array([[idx5[tuple(a[t] + b[t] for t in range(n))] for b in m3] for a in m2], dtype=np.int64)
    W35_wts = [w for w in range(n) for _ in range(5)]
    pairs_by_W = [[] for _ in range(n)]
    for u in range(35):
        for v in range(u, 35):
            pairs_by_W[(W35_wts[u] + W35_wts[v]) % n].append((u, v))
    triples_by_w = [[] for _ in range(n)]
    for u in range(35):
        wu = W35_wts[u]
        for v in range(u, 35):
            wuv = wu + W35_wts[v]
            for x in range(v, 35):
                triples_by_w[(wuv + W35_wts[x]) % n].append((u, v, x))
    idx3_by_w = [{t: i for i, t in enumerate(triples_by_w[w])} for w in range(n)]

    t_idx_map = {}
    for w3 in range(n):
        idx3_w = idx3_by_w[w3]
        for k in range(35):
            w2 = (w3 - W35_wts[k]) % n
            t_idx_map[(w3, k)] = np.array([idx3_w[tuple(sorted((u, v, k)))] for (u, v) in pairs_by_W[w2]], dtype=np.int64)

    # Precompute integer Terracini vectors L8
    rng_t = np.random.default_rng(777)
    L8_int = rng_t.integers(1, 20, size=(8, 7), dtype=np.int64)

    pair_ab_list = [(a, b) for a in range(35) for b in range(a + 1, 35)]
    n_hash = 680
    n_slots = 4
    H_r_idx = np.zeros((len(pair_ab_list), n_slots), dtype=np.int64)
    ptr = 0
    for pid in range(len(pair_ab_list)):
        for s in range(n_slots):
            H_r_idx[pid, s] = ptr % n_hash
            ptr += 1

    inc_by_c = [[] for _ in range(35)]
    for pid, (a, b) in enumerate(pair_ab_list):
        inc_by_c[a].append((pid, b, 1))
        inc_by_c[b].append((pid, a, -1))

    Di_mats = []
    for i in range(7):
        Di = np.zeros((len(m2), len(m3)), dtype=np.int64)
        for j, a in enumerate(m3):
            if a[i] >= 1:
                b = list(a)
                b[i] -= 1
                Di[idx2[tuple(b)], j] = a[i]
        Di_mats.append(Di)

    for p in primes:
        tp = time.time()
        K8 = K8_int % p
        assert rank_blas(K8, p) == 8

        # K_8 * S_2 -> S_4 (rk = 196)
        K8S2 = np.zeros((8 * len(m2), len(m4)), dtype=np.int64)
        rr = 0
        for a in range(8):
            nz = np.nonzero(K8[a])[0]
            for mb in m2:
                for ia in nz:
                    ms = tuple(m2[ia][t] + mb[t] for t in range(n))
                    K8S2[rr, idx4[ms]] = (K8S2[rr, idx4[ms]] + K8[a, ia]) % p
                rr += 1
        assert rank_blas(K8S2, p) == 196

        w0_idx4 = m4_by_w[0]
        row_w0 = [a * len(m2) + b for a in range(8) for b, mb in enumerate(m2) if (K8_wts[a] + wt(mb)) % n == 0]
        F4_w0_sub = nullspace_blas(K8S2[np.ix_(row_w0, w0_idx4)], p)
        assert len(F4_w0_sub) == 2
        F4 = np.zeros(len(m4), dtype=np.int64)
        F4[w0_idx4] = (F4_w0_sub[0] + 3 * F4_w0_sub[1]) % p
        assert np.all((K8S2 @ F4) % p == 0)

        C2 = cat_matrix(F4, m4, n, m2, m2)
        C3 = cat_matrix(F4, m4, n, m1, m3)
        assert rank_blas(C2, p) == 20 and rank_blas(C3, p) == 7

        # S_1 * K_8 -> S_3 (rk 56) & minimal cubic generators I_3^{min} (21 = 3 per weight)
        S1K8 = np.zeros((56, len(m3)), dtype=np.int64)
        S1K8_wts = []
        rr = 0
        for a in range(8):
            nz = np.nonzero(K8[a])[0]
            for i in range(7):
                for ia in nz:
                    ma = list(m2[ia])
                    ma[i] += 1
                    S1K8[rr, idx3[tuple(ma)]] = (S1K8[rr, idx3[tuple(ma)]] + K8[a, ia]) % p
                S1K8_wts.append((K8_wts[a] + i) % n)
                rr += 1
        assert rank_blas(S1K8, p) == 56

        I3_min_rows, I3_min_wts = [], []
        for w in range(n):
            cols_w = m3_by_w[w]
            r1_w = [i for i, a in enumerate(m1) if wt(a) == (-w) % n]
            Iw = nullspace_blas(C3.T[np.ix_(r1_w, cols_w)], p)
            s1k8_w = S1K8[[j for j, ww in enumerate(S1K8_wts) if ww == w]][:, cols_w]
            cur = s1k8_w.copy()
            rk_cur = rank_blas(cur, p)
            assert rk_cur == 8
            picked = 0
            for row in Iw:
                cand = np.vstack([cur, row[None, :]])
                if rank_blas(cand, p) > rk_cur:
                    full = np.zeros(len(m3), dtype=np.int64)
                    full[cols_w] = row
                    I3_min_rows.append(full)
                    I3_min_wts.append(w)
                    cur = cand
                    rk_cur += 1
                    picked += 1
                    if picked == 3:
                        break
            assert picked == 3
        I3_min = np.array(I3_min_rows, dtype=np.int64)
        I3_all = np.vstack([S1K8, I3_min])
        I3_by_w = [I3_all[[j for j, ww in enumerate(S1K8_wts + I3_min_wts) if ww == w]] for w in range(n)]

        # S_1 * I_3 = I_4 (rk 209)
        S1I3 = np.zeros((7 * 77, len(m4)), dtype=np.int64)
        rr = 0
        for j in range(77):
            nz = np.nonzero(I3_all[j])[0]
            for i in range(7):
                for ia in nz:
                    ma = list(m3[ia])
                    ma[i] += 1
                    S1I3[rr, idx4[tuple(ma)]] = (S1I3[rr, idx4[tuple(ma)]] + I3_all[j, ia]) % p
                rr += 1
        assert rank_blas(S1I3, p) == 209

        # Sym^2(K_8) -> S_4 (rk 36)
        Sym2K8 = np.zeros((36, len(m4)), dtype=np.int64)
        rr = 0
        for a in range(8):
            nza = np.nonzero(K8[a])[0]
            for b in range(a, 8):
                nzb = np.nonzero(K8[b])[0]
                for ia in nza:
                    for ib in nzb:
                        ms = tuple(m2[ia][t] + m2[ib][t] for t in range(n))
                        Sym2K8[rr, idx4[ms]] = (Sym2K8[rr, idx4[ms]] + K8[a, ia] * K8[b, ib]) % p
                rr += 1
        assert rank_blas(Sym2K8, p) == 36

        # (I^2)_6 = I_3 * I_3 = S_6 (rk 924)
        rk_I2_6 = 0
        for W in range(n):
            m_out = [m6[c] for c in m6_by_w[W]]
            idx_out = {v: i for i, v in enumerate(m_out)}
            D_out = len(m_out)
            blocks = []
            for w1 in range(n):
                w2 = (W - w1) % n
                if w2 < w1:
                    continue
                I1 = I3_by_w[w1][:, m3_by_w[w1]]
                I2 = I3_by_w[w2][:, m3_by_w[w2]]
                mons1 = [m3[i] for i in m3_by_w[w1]]
                mons2 = [m3[i] for i in m3_by_w[w2]]
                valid = [np.array([idx_out[tuple(ma[t] + mb[t] for t in range(n))] for mb in mons2], dtype=np.int64) for ma in mons1]
                L1, L2 = len(I1), len(I2)
                if w1 == w2:
                    Pblk = np.zeros((L1 * (L1 + 1) // 2, D_out), dtype=np.int64)
                    rr = 0
                    for i in range(L1):
                        cnt = L1 - i
                        bm = np.zeros((cnt, D_out), dtype=np.int64)
                        for ia in np.nonzero(I1[i])[0]:
                            bm[:, valid[ia]] = (bm[:, valid[ia]] + I1[i, ia] * I1[i:, :]) % p
                        Pblk[rr:rr + cnt] = bm
                        rr += cnt
                else:
                    Pblk = np.zeros((L1 * L2, D_out), dtype=np.int64)
                    rr = 0
                    for i in range(L1):
                        bm = np.zeros((L2, D_out), dtype=np.int64)
                        for ia in np.nonzero(I1[i])[0]:
                            bm[:, valid[ia]] = (bm[:, valid[ia]] + I1[i, ia] * I2) % p
                        Pblk[rr:rr + L2] = bm
                        rr += L2
                blocks.append(Pblk)
            rk_I2_6 += rank_blas(np.vstack(blocks), p)
        assert rk_I2_6 == 924

        # M_psi: S_3 -> (S_2 / K_8)^7 (rk 84)
        K8_perp = nullspace_blas(K8, p)
        M_psi = np.vstack([matmul_mod_blas(K8_perp, Di, p) for Di in Di_mats])
        assert rank_blas(M_psi, p) == 84

        # R_1 * F_4 and W_{35}
        trans_vecs = []
        for i in range(n):
            v = np.zeros(len(m5), dtype=np.int64)
            for j, b in enumerate(m4):
                if F4[j]:
                    nb = list(b)
                    nb[i] += 1
                    v[idx5[tuple(nb)]] = (v[idx5[tuple(nb)]] + (b[i] + 1) * F4[j]) % p
            trans_vecs.append(v)

        W35_vecs = []
        rk_I2_5 = 0
        for w in range(n):
            cols_w = m5_by_w[w]
            idx_cw = {col: j for j, col in enumerate(cols_w)}
            eq_rows = []
            for a in range(8):
                If = I3_by_w[(w - K8_wts[a]) % n]
                nza = np.nonzero(K8[a])[0]
                for f_row in If:
                    nzf = np.nonzero(f_row)[0]
                    row = np.zeros(len(cols_w), dtype=np.int64)
                    for ia in nza:
                        ma, ca = m2[ia], K8[a, ia]
                        for ib in nzf:
                            ms = tuple(ma[t] + m3[ib][t] for t in range(n))
                            row[idx_cw[idx5[ms]]] = (row[idx_cw[idx5[ms]]] + ca * f_row[ib]) % p
                    eq_rows.append(row)
            eq_mat = np.array(eq_rows, dtype=np.int64)
            W_w = nullspace_blas(eq_mat, p)
            assert len(W_w) == 6
            rk_I2_5 += len(cols_w) - len(W_w)
            tv = trans_vecs[w][cols_w]
            assert np.all((eq_mat @ tv) % p == 0)
            cur = tv[None, :]
            rk_c = 1
            picked = 0
            for row in W_w:
                cand = np.vstack([cur, row[None, :]])
                if rank_blas(cand, p) > rk_c:
                    full = np.zeros(len(m5), dtype=np.int64)
                    full[cols_w] = row
                    W35_vecs.append(full)
                    cur = cand
                    rk_c += 1
                    picked += 1
                    if picked == 5:
                        break
            assert picked == 5
        assert rk_I2_5 == 420
        W35 = np.array(W35_vecs, dtype=np.int64)
        all_G = np.vstack([W35, np.array(trans_vecs, dtype=np.int64)])

        # Compute Ell (8 x 42 x 7) and C12 (21 x 42 x 28)
        Ell = np.zeros((8, 42, len(m1)), dtype=np.int64)
        for a in range(8):
            rhs = np.zeros((len(m3), 42), dtype=np.int64)
            nza = np.nonzero(K8[a])[0]
            for j_m, b_m in enumerate(m3):
                for ia in nza:
                    ms = tuple(m2[ia][t] + b_m[t] for t in range(n))
                    rhs[j_m] = (rhs[j_m] - K8[a, ia] * all_G[:, idx5[ms]]) % p
            Ell[a] = solve_int64(C3, rhs, p).T

        C12 = np.zeros((21, 42, len(m2)), dtype=np.int64)
        for b in range(21):
            rhs = np.zeros((len(m2), 42), dtype=np.int64)
            nzb = np.nonzero(I3_min[b])[0]
            for j_m, b_m in enumerate(m2):
                for ib in nzb:
                    ms = tuple(m3[ib][t] + b_m[t] for t in range(n))
                    rhs[j_m] = (rhs[j_m] - I3_min[b, ib] * all_G[:, idx5[ms]]) % p
            C12[b] = solve_int64(C2, rhs, p).T

        Ell_f = Ell.astype(np.float64)
        C12_f = C12.astype(np.float64)
        G_14_by_w = [all_G[:, pair_14[:, m4_by_w[w]]].astype(np.float64) for w in range(n)]
        G_23_by_w = [all_G[:, pair_23[:, m3_by_w[w]]].astype(np.float64) for w in range(n)]

        # Build L_W, verify ALL 245 cross-translation + 28 pure-translation gauge checks, extract J2_by_W
        J2_by_W, mu2_rks = [], []
        cross_chk = trans_chk = 0
        for W in range(n):
            cols_H6 = m6_by_w[W]
            nH6 = len(cols_H6)
            lam_as = [a for a in range(8) if K8_wts[a] == W]
            nLam = len(lam_as)
            nUnk = nH6 + nLam + 21
            idx_h6_loc = {col: j for j, col in enumerate(cols_H6)}

            row_blocks, eq_a, eq_b = [], [], []
            cur_r = 0
            for a in range(8):
                w_out = (W - K8_wts[a]) % n
                outs = m4_by_w[w_out]
                blk = np.zeros((len(outs), nUnk), dtype=np.int64)
                nza = np.nonzero(K8[a])[0]
                for r_i, m4_idx in enumerate(outs):
                    mb = m4[m4_idx]
                    for ia in nza:
                        ms = idx6[tuple(m2[ia][t] + mb[t] for t in range(n))]
                        blk[r_i, idx_h6_loc[ms]] = (blk[r_i, idx_h6_loc[ms]] + K8[a, ia]) % p
                if a in lam_as:
                    blk[:, nH6 + lam_as.index(a)] = F4[outs] % p
                row_blocks.append(blk)
                eq_a.append((cur_r, cur_r + len(outs), w_out))
                cur_r += len(outs)

            for b in range(21):
                w_out = (W - I3_min_wts[b]) % n
                outs = m3_by_w[w_out]
                blk = np.zeros((len(outs), nUnk), dtype=np.int64)
                nzb = np.nonzero(I3_min[b])[0]
                for r_i, m3_idx in enumerate(outs):
                    mb = m3[m3_idx]
                    for ib in nzb:
                        ms = idx6[tuple(m3[ib][t] + mb[t] for t in range(n))]
                        blk[r_i, idx_h6_loc[ms]] = (blk[r_i, idx_h6_loc[ms]] + I3_min[b, ib]) % p
                blk[:, nH6 + nLam + b] = C3[outs, (-w_out) % n] % p
                row_blocks.append(blk)
                eq_b.append((cur_r, cur_r + len(outs), w_out))
                cur_r += len(outs)

            L_W = np.vstack(row_blocks)
            assert rank_blas(L_W, p) == nUnk
            Cok_W = nullspace_blas(L_W.T, p)

            cross_pairs = [(u, 35 + i) for u in range(35) for i in range(7) if (W35_wts[u] + i) % n == W]
            trans_pairs = [(35 + i, 35 + j) for i in range(7) for j in range(i, 7) if (i + j) % n == W]
            cross_chk += len(cross_pairs)
            trans_chk += len(trans_pairs)
            gauge_pairs = cross_pairs + trans_pairs
            pairs = pairs_by_W[W]
            all_p = gauge_pairs + pairs
            RHS_all = np.zeros((cur_r, len(all_p)), dtype=np.int64)

            assert len(m2) * (p - 1) ** 2 < (1 << 52)
            for a in range(8):
                r0, r1, w_out = eq_a[a]
                M_uv = np.rint(np.einsum('um,vmk->uvk', Ell_f[a], G_14_by_w[w_out])).astype(np.int64) % p
                for kp, (u, v) in enumerate(all_p):
                    val = M_uv[u, v]
                    if u != v:
                        val = (val + M_uv[v, u]) % p
                    RHS_all[r0:r1, kp] = (-val) % p
            for b in range(21):
                r0, r1, w_out = eq_b[b]
                M_uv = np.rint(np.einsum('um,vmk->uvk', C12_f[b], G_23_by_w[w_out])).astype(np.int64) % p
                for kp, (u, v) in enumerate(all_p):
                    val = M_uv[u, v]
                    if u != v:
                        val = (val + M_uv[v, u]) % p
                    RHS_all[r0:r1, kp] = (-val) % p

            Q_all = matmul_mod_blas(Cok_W, RHS_all, p)
            assert np.all(Q_all[:, :len(gauge_pairs)] == 0), f"Gauge invariance FAILED at W={W}, p={p}"
            J2b = rowbasis_blas(Q_all[:, len(gauge_pairs):], p)
            mu2_rks.append(len(J2b))
            J2_by_W.append(J2b)

        assert cross_chk == 245 and trans_chk == 28
        assert mu2_rks == [35, 36, 36, 36, 36, 36, 36] and sum(mu2_rks) == 251

        # Degree-3 dual space E_3 = (J_3)^perp
        E3_by_w, E3_dims = [], []
        for w3 in range(n):
            D3 = len(triples_by_w[w3])
            J3_rows = np.zeros((5 * 251, D3), dtype=np.int64)
            rr = 0
            for k in range(35):
                w2 = (w3 - W35_wts[k]) % n
                J2b = J2_by_W[w2]
                J3_rows[rr:rr + len(J2b), t_idx_map[(w3, k)]] = J2b
                rr += len(J2b)
            E3_w = nullspace_blas(J3_rows, p)
            E3_by_w.append(E3_w)
            E3_dims.append(len(E3_w))
        assert E3_dims == [19, 18, 18, 18, 18, 18, 18] and sum(E3_dims) == 127

        # Degree-4 emptiness: batched exact BLAS assembly of H @ M_{w4}
        rng_h = np.random.default_rng(98765 if p == primes[0] else 12345)
        H_w_mat = rng_h.integers(1, p, size=(len(pair_ab_list), n_slots, 90), dtype=np.int64)
        W_stack_c = [
            np.vstack([H_w_mat[pid] for (pid, _, _) in inc_by_c[c]]).astype(np.float64)
            for c in range(35)
        ]
        offsets_by_w4 = []
        H_M_list = [np.zeros((n_hash, 635), dtype=np.int64) for _ in range(n)]
        for w4 in range(n):
            off = [0]
            for k in range(35):
                off.append(off[-1] + E3_dims[(w4 - W35_wts[k]) % n])
            offsets_by_w4.append(off)

        for w3 in range(n):
            E3w = E3_by_w[w3]
            for c in range(35):
                Ce = E3w[:, t_idx_map[(w3, c)]].T
                P_all = matmul_mod_blas(W_stack_c[c], Ce, p).reshape(34, n_slots, -1)
                for idx_e, (pid, partner, sgn) in enumerate(inc_by_c[c]):
                    w4 = (w3 + W35_wts[partner]) % n
                    off = offsets_by_w4[w4]
                    rows = H_r_idx[pid]
                    if sgn > 0:
                        H_M_list[w4][rows, off[partner]:off[partner + 1]] = (
                            H_M_list[w4][rows, off[partner]:off[partner + 1]] + P_all[idx_e]
                        ) % p
                    else:
                        H_M_list[w4][rows, off[partner]:off[partner + 1]] = (
                            H_M_list[w4][rows, off[partner]:off[partner + 1]] - P_all[idx_e]
                        ) % p

        w4_rks = []
        for w4 in range(n):
            rk4 = rank_blas(H_M_list[w4], p)
            assert rk4 == 635
            if p == primes[-1] and w4 == 0:
                assert rank_int64(H_M_list[w4], p) == 635
            w4_rks.append(rk4)

        # Corollary 2 Terracini dominance check: rk(dSigma_8 -> Sym^2(K8)^vee) = 36/36 & rk(Cat_2) = 28/28
        T56 = np.zeros((56, len(m4)), dtype=np.int64)
        F_sum = F4.copy()
        L8 = L8_int % p
        for i in range(8):
            v = L8[i]
            for idx, a in enumerate(m4):
                val = 1
                for c in range(7):
                    if a[c]:
                        val = (val * pow(int(v[c]), a[c], p)) % p
                F_sum[idx] = (F_sum[idx] + val) % p
            for j in range(7):
                for idx, a in enumerate(m4):
                    if a[j] >= 1:
                        val = a[j]
                        for c in range(7):
                            e = a[c] - (1 if c == j else 0)
                            if e:
                                val = (val * pow(int(v[c]), e, p)) % p
                        T56[i * 7 + j, idx] = val % p
        rk_terr = rank_blas(matmul_mod_blas(Sym2K8, T56.T, p), p)
        rk_c2_sum = rank_blas(cat_matrix(F_sum, m4, n, m2, m2), p)
        assert rk_terr == 36 and rk_c2_sum == 28

        print(f"  [p={p}] PASSED [{time.time()-tp:.2f}s]: prereqs OK (K8=8/8, L=1079/1079), gauge 245+28=273/273 ZERO, "
              f"rk(mu_2)=251, E3=127, deg4={w4_rks}, Cor.2 Terracini=36/36 & Cat2=28/28")
    print(f"  Block 2 TOTAL (dual-prime + int64 cross-check): {time.time()-t0:.2f}s\n")


# =============================================================================
# BLOCK 3: Theorem 3 — Smoothable Intersections L_{6,4} cap R_{35} & L_{7,4} cap R_{44}
# =============================================================================
def verify_block3_quartic_smoothable():
    t0 = time.time()
    print("=== BLOCK 3: Theorem 3 -- Mod-5 Hensel Witnesses & Explicit 5-adic Lift to mod 5^4 = 625 ===")
    cases = [
        (6, [([0, 0, 3, 0, 3, 0], 6), ([3, 4, 3, 3, 3, 4], 6), ([0, 3, 4, 4, 3, 0], 6), ([4, 0, 0, 4, 0, 0], 3)]),
        (7, [([0, 0, 2, 1, 3, 2, 4], 7), ([0, 0, 0, 0, 1, 1, 2], 7), ([0, 2, 2, 4, 1, 4, 3], 7), ([0, 0, 2, 4, 2, 2, 2], 7)]),
    ]
    for n, seeds in cases:
        vecs = []
        for base, orb in seeds:
            for s in range(orb):
                vecs.append([base[(i - s) % n] for i in range(n)])
        M = len(vecs)
        assert M == n * (n + 1) // 2 and len({tuple(v) for v in vecs}) == M
        m2, m3 = mons(n, 2), mons(n, 3)

        def eval_phi(W, mod):
            out = np.zeros(len(m3), dtype=np.int64)
            for w in W:
                for idx, a in enumerate(m3):
                    val = 1
                    for c in range(n):
                        if a[c]:
                            val = (val * pow(int(w[c]), a[c], mod)) % mod
                    out[idx] = (out[idx] + val) % mod
            for idx, a in enumerate(m3):
                if max(a) == 3:
                    out[idx] = (out[idx] - 1) % mod
            return out

        def eval_jac(W, mod):
            J = np.zeros((len(m3), M * n), dtype=np.int64)
            for j, w in enumerate(W):
                for c in range(n):
                    for idx, a in enumerate(m3):
                        if a[c] >= 1:
                            val = a[c]
                            for k in range(n):
                                e = a[k] - (1 if k == c else 0)
                                if e:
                                    val = (val * pow(int(w[k]), e, mod)) % mod
                            J[idx, j * n + c] = val % mod
            return J

        W = np.array(vecs, dtype=np.int64)
        assert np.all(eval_phi(W, 5) == 0)
        J5 = eval_jac(W, 5)
        _, rkJ, pivs = rref_int64(J5, 5)
        assert rkJ == len(m3)

        J_inv5 = solve_int64(J5[:, pivs], np.eye(len(m3), dtype=np.int64), 5)
        W_flat = W.reshape(-1).copy()
        for step in range(1, 4):
            mod_prev = 5 ** step
            mod_next = 5 ** (step + 1)
            res = eval_phi(W_flat.reshape(M, n), mod_next)
            assert np.all(res % mod_prev == 0)
            q = (res // mod_prev) % 5
            delta = (-J_inv5 @ q) % 5
            W_flat[pivs] = (W_flat[pivs] + mod_prev * delta) % mod_next
            assert np.all(eval_phi(W_flat.reshape(M, n), mod_next) == 0)

        B5 = np.zeros((M, M), dtype=np.int64)
        for j, w in enumerate(W_flat.reshape(M, n)):
            for idx, a in enumerate(m2):
                val = 1
                for c in range(n):
                    if a[c]:
                        val = (val * pow(int(w[c]), a[c], 5)) % 5
                B5[idx, j] = val
        assert rank_int64(B5, 5) == M
        print(f"  n={n} (M={M}, dim R_3={len(m3)}): distinct={M}/{M}, Phi_n==0 mod 5^4=625, "
              f"rk(B)={M}/{M}, rk(D Phi_n)={len(m3)}/{len(m3)} PASSED")
    print(f"  Block 3 TOTAL: {time.time()-t0:.2f}s\n")


if __name__ == "__main__":
    t_all = time.time()
    verify_block1_fourfold_deg13()
    verify_block2_quartic_sevenfold()
    verify_block3_quartic_smoothable()
    print(f"ALL CERTIFICATES PASSED IN {time.time()-t_all:.2f}s")
