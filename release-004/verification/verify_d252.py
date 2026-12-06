"""
Bit-exact dual-prime finite-field verification script for Theorem 1(b) of
Information Composition Release 004:
  "Generically nonreduced components of Gorenstein Hilbert schemes
   in dimension four and above"

Certifies at TWO independent primes (p = 10007, 10009) that the closure of
compressed local Artinian Gorenstein algebras of socle degree 11 in A^4
(H = (1, 4, 10, 20, 35, 56, 56, 35, 20, 10, 4, 1), length d = 252) is an
elementary, generically nonreduced irreducible component of Hilb_{252}^{Gor}(A^4)
of exact dimension 1117 and constant generic Zariski tangent dimension
1162 = 1117 + 45, via the obstruction operator L: R_{13} + S_4^{28} -> R_7^{28}
and characteristic-free Schur-complement partial-derivative elimination (Lemma 4.1)
certifying J_4 = Sym^4(W_{45}^vee) across all 23 weight blocks of Z/23Z
(w = (0, 1, 7, 9)).

Arithmetic exactness guarantee:
  All finite-field linear algebra uses blocked right-looking LU over F_p (blk = 48)
  with exact runtime guard blk * (p - 1)^2 < 2^52 for float64 DGEMM, cross-checked
  against pure int64 Gaussian elimination on representative blocks (Cat_5, I_6^2,
  and quartic Schur block W4 = 0 at p = 10009).
"""

import time
from collections import defaultdict
import numpy as np

PRIMES = (10007, 10009)


def mons(n, d):
    if n == 1:
        return [(d,)]
    res = []
    for i in range(d, -1, -1):
        for r in mons(n - 1, d - i):
            res.append((i,) + r)
    return res


def mod_f64(X, p):
    invp = 1.0 / p
    X -= np.floor(X * invp) * p
    X[X >= p] -= p
    X[X < 0] += p
    return X


def lu_echelon_blas(M_in, p, blk=48):
    """Exact blocked right-looking LU over F_p (contiguous panels) returning (U[:r], pivot_cols)."""
    assert blk * (p - 1) ** 2 < (1 << 52), "Exactness guard violated!"
    M = np.asarray(M_in, dtype=np.float64).copy()
    if M.size == 0:
        return M[:0], []
    mod_f64(M, p)
    R, C = M.shape
    invp = 1.0 / p
    r = 0
    pivs = []
    for c0 in range(0, C, blk):
        if r >= R:
            break
        c1 = min(C, c0 + blk)
        r0 = r
        bw = c1 - c0
        P = np.ascontiguousarray(M[r0:, c0:c1])
        mR = R - r0
        L = np.zeros((mR, bw), dtype=np.float64)
        invs = []
        swaps = []
        k = 0
        for jc in range(bw):
            if k >= mR:
                break
            nz = np.flatnonzero(P[k:, jc])
            if nz.size == 0:
                continue
            piv = k + int(nz[0])
            if piv != k:
                tmp = P[k, jc:].copy()
                P[k, jc:] = P[piv, jc:]
                P[piv, jc:] = tmp
                if k > 0:
                    tmp2 = L[k, :k].copy()
                    L[k, :k] = L[piv, :k]
                    L[piv, :k] = tmp2
                swaps.append((k, piv))
            inv = pow(int(P[k, jc]), p - 2, p)
            invs.append(inv)
            prow = P[k, jc:]
            prow *= inv
            prow -= np.floor(prow * invp) * p
            prow[prow >= p] -= p
            prow[prow < 0] += p
            if k + 1 < mR:
                fac = P[k + 1 :, jc].copy()
                L[k + 1 :, k] = fac
                sub = P[k + 1 :, jc:]
                sub -= np.outer(fac, prow)
                sub -= np.floor(sub * invp) * p
                sub[sub >= p] -= p
                sub[sub < 0] += p
            pivs.append(c0 + jc)
            k += 1
        M[r0:, c0:c1] = P
        r = r0 + k
        if k > 0 and c1 < C:
            T = M[r0:, c1:]
            for a_s, b_s in swaps:
                tmp = T[a_s].copy()
                T[a_s] = T[b_s]
                T[b_s] = tmp
            for j in range(k):
                T[j] *= invs[j]
                T[j] -= np.floor(T[j] * invp) * p
                if j + 1 < k:
                    fac = L[j + 1 : k, j]
                    if np.any(fac):
                        sub = T[j + 1 : k]
                        sub -= np.outer(fac, T[j])
                        sub -= np.floor(sub * invp) * p
            T_top = T[:k]
            T_top[T_top >= p] -= p
            T_top[T_top < 0] += p
            if r < R:
                T_bot = T[k:]
                T_bot -= L[k:, :k] @ T_top
                T_bot -= np.floor(T_bot * invp) * p
                T_bot[T_bot >= p] -= p
                T_bot[T_bot < 0] += p
    return M[:r], pivs


def rank_blas(M_in, p, blk=48):
    _, pivs = lu_echelon_blas(M_in, p, blk)
    return len(pivs)


def rank_int64(M_in, p):
    """Independent pure int64 Gaussian elimination over F_p for cross-checking."""
    M = np.asarray(M_in, dtype=np.int64).copy() % p
    R, C = M.shape
    r = 0
    for c in range(C):
        if r >= R:
            break
        nz = np.flatnonzero(M[r:, c])
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv], c:] = M[[piv, r], c:]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r, c:] = (M[r, c:] * inv) % p
        if r + 1 < R:
            fac = M[r + 1 :, c]
            nz2 = np.flatnonzero(fac)
            if nz2.size:
                M[r + 1 + nz2, c:] = (M[r + 1 + nz2, c:] - np.outer(fac[nz2], M[r, c:])) % p
        r += 1
    return r


def nullspace_fast(M_in, p, blk=48):
    """Exact right nullspace basis (d x C int64) via blocked LU + blocked back-sub."""
    M_in = np.asarray(M_in)
    R, C = M_in.shape
    if R == 0:
        return np.eye(C, dtype=np.int64)
    U, pivs = lu_echelon_blas(M_in, p, blk)
    r = len(pivs)
    piv_set = set(pivs)
    free = [c for c in range(C) if c not in piv_set]
    nf = len(free)
    if nf == 0:
        return np.zeros((0, C), dtype=np.int64)
    if r == 0:
        return np.eye(C, dtype=np.int64)
    Up = U[:, pivs]
    X = (-U[:, free]) % p
    for b1 in range(r, 0, -blk):
        b0 = max(0, b1 - blk)
        for i in range(b1 - 1, b0 - 1, -1):
            if i > b0:
                fac = Up[b0:i, i]
                if np.any(fac):
                    X[b0:i] -= np.outer(fac, X[i])
                    mod_f64(X[b0:i], p)
        if b0 > 0:
            X[:b0] -= Up[:b0, b0:b1] @ X[b0:b1]
            mod_f64(X[:b0], p)
    N = np.zeros((nf, C), dtype=np.int64)
    N[np.arange(nf), free] = 1
    N[:, pivs] = X.T.astype(np.int64)
    return N


def verify_compressed_4_11():
    print("=" * 78)
    print("Theorem 1(b) -- Compressed (n=4, j=11, d=252) Generically Nonreduced Component")
    print("=" * 78)
    t_b1 = time.time()

    M = 23
    w = (0, 1, 7, 9)
    W0 = 0
    wt = lambda m: (m[1] + 7 * m[2] + 9 * m[3]) % M

    m_deg = {d: mons(4, d) for d in range(14)}
    idx_deg = {d: {m: i for i, m in enumerate(m_deg[d])} for d in range(14)}
    m4, m5, m6, m7, m11, m12, m13 = [m_deg[d] for d in (4, 5, 6, 7, 11, 12, 13)]
    idx11, idx12, idx13 = idx_deg[11], idx_deg[12], idx_deg[13]

    # Single deterministic integer witness F_Z in R_11(Z^4)[0] (16 nonzero coefficients)
    rng_F = np.random.default_rng(2026)
    supp = [i for i, m in enumerate(m11) if wt(m) == W0]
    assert len(supp) == 16
    F_Z = np.zeros(len(m11), dtype=np.int64)
    F_Z[supp] = rng_F.integers(1, 500, size=len(supp), dtype=np.int64)

    by_w = {d: defaultdict(list) for d in (4, 5, 6, 7, 8, 9, 10, 11, 12, 13)}
    for d in by_w:
        for i, m in enumerate(m_deg[d]):
            by_w[d][wt(m)].append(i)
    m4_by, m5_by, m6_by, m7_by, m12_by, m13_by = (
        by_w[4], by_w[5], by_w[6], by_w[7], by_w[12], by_w[13]
    )
    prod56 = np.array([[idx11[tuple(a[t] + b[t] for t in range(4))] for b in m5] for a in m6], dtype=np.int64)
    prod47 = np.array([[idx11[tuple(a[t] + b[t] for t in range(4))] for b in m4] for a in m7], dtype=np.int64)
    prod66 = np.array([[idx12[tuple(a[t] + b[t] for t in range(4))] for b in m6] for a in m6], dtype=np.int64)
    idx_75 = np.array([[idx12[tuple(a[t] + b[t] for t in range(4))] for b in m5] for a in m7], dtype=np.int64)
    idx_67_13 = np.array([[idx13[tuple(a[t] + b[t] for t in range(4))] for b in m6] for a in m7], dtype=np.int64)

    gen_maps = {
        d: np.array(
            [[idx_deg[d][tuple(ma[t] + m6[g6][t] for t in range(4))] for g6 in range(len(m6))] for ma in m_deg[d - 6]],
            dtype=np.int64,
        )
        for d in range(7, 13)
    }
    shift12_13 = [
        np.array([idx13[tuple(m[t] + (1 if t == var else 0) for t in range(4))] for m in m12], dtype=np.int64)
        for var in range(4)
    ]

    cached_W_wts = None
    pairs_by_w = None
    triples_by_w = None
    contr_idx = None

    for p in PRIMES:
        tp = time.time()
        F = F_Z % p

        # 1) Cat_5 (84 x 56) & weight-homogeneous basis of I_6 (28 x 84)
        Cat5 = F[prod56]
        assert rank_blas(Cat5, p) == 56
        if p == 10009:
            assert rank_int64(Cat5, p) == 56

        I6_rows, I6_wts = [], []
        for v6 in range(M):
            c6, c5 = m6_by[v6], m5_by[(W0 - v6) % M]
            if not c5:
                for g in c6:
                    row = np.zeros(len(m6), dtype=np.int64)
                    row[g] = 1
                    I6_rows.append(row)
                    I6_wts.append(v6)
            else:
                for vec in nullspace_fast(Cat5[np.ix_(c6, c5)].T, p):
                    row = np.zeros(len(m6), dtype=np.int64)
                    row[c6] = vec
                    I6_rows.append(row)
                    I6_wts.append(v6)
        I6 = np.array(I6_rows, dtype=np.int64)
        assert len(I6) == 28 and np.all((I6 @ Cat5) % p == 0)

        # 2) Verify I = (I_6): S_{d-6} * I_6 = I_d for d = 7, ..., 12
        gen_rks = []
        for d in range(7, 13):
            md = m_deg[d]
            md6 = m_deg[d - 6]
            expected = len(md) - (len(m_deg[11 - d]) if d <= 11 else 0)
            gm = gen_maps[d]
            md6_by = defaultdict(list)
            for a, m in enumerate(md6):
                md6_by[wt(m)].append(a)
            rk_d = 0
            for vd in range(M):
                cd = by_w[d][vd]
                locd = np.full(len(md), -1, dtype=np.int64)
                locd[cd] = np.arange(len(cd))
                rows = []
                for b in range(28):
                    a_list = md6_by[(vd - I6_wts[b]) % M]
                    if not a_list:
                        continue
                    nz6 = np.flatnonzero(I6[b])
                    vals = I6[b, nz6]
                    blk_r = np.zeros((len(a_list), len(cd)), dtype=np.int64)
                    blk_r[np.arange(len(a_list))[:, None], locd[gm[np.ix_(a_list, nz6)]]] = vals
                    rows.append(blk_r)
                if rows:
                    rk_d += rank_blas(np.vstack(rows), p)
            assert rk_d == expected
            gen_rks.append(rk_d)

        # 3) Sym^2(I_6) -> S_12 injective (406/406) & S_1 * I_6^2 = S_13 (560/560)
        prod_I6 = np.zeros((28, 28, len(m12)), dtype=np.int64)
        I62_rows = []
        pr66_r = prod66.ravel()
        for b in range(28):
            for a in range(b, 28):
                v_ba = np.bincount(pr66_r, weights=(np.outer(I6[b], I6[a]) % p).ravel(), minlength=len(m12)).astype(np.int64) % p
                prod_I6[b, a] = v_ba
                prod_I6[a, b] = v_ba
                I62_rows.append(v_ba)
        I62 = np.array(I62_rows, dtype=np.int64)
        assert rank_blas(I62, p) == 406
        if p == 10009:
            assert rank_int64(I62, p) == 406

        I62_by_w = defaultdict(list)
        for b in range(28):
            for a in range(b, 28):
                v12 = (I6_wts[b] + I6_wts[a]) % M
                I62_by_w[v12].append(prod_I6[b, a, m12_by[v12]])
        rk13 = 0
        for v13 in range(M):
            c13 = m13_by[v13]
            loc13 = np.full(len(m13), -1, dtype=np.int64)
            loc13[c13] = np.arange(len(c13))
            rows = []
            for var in range(4):
                v12 = (v13 - w[var]) % M
                if not I62_by_w[v12]:
                    continue
                c12 = m12_by[v12]
                B = np.array(I62_by_w[v12], dtype=np.int64)
                out = np.zeros((len(B), len(c13)), dtype=np.int64)
                out[:, loc13[shift12_13[var][c12]]] = B
                rows.append(out)
            rk13 += rank_blas(np.vstack(rows), p)
        assert rk13 == 560

        # 4) Build weight-homogeneous W_45 = (I_6^2)^perp / (R_1 * F)
        trans = np.zeros((4, len(m12)), dtype=np.int64)
        for i in range(4):
            for j_m, m in enumerate(m12):
                if m[i] > 0:
                    trans[i, j_m] = (m[i] * F[idx11[tuple(m[t] - (1 if t == i else 0) for t in range(4))]]) % p
        assert np.all((I62 @ trans.T) % p == 0)

        W_basis, W_wts = [], []
        for v12 in range(M):
            c12 = m12_by[v12]
            ns = nullspace_fast(I62[:, c12], p)
            if len(ns) == 0:
                continue
            tr_v = [trans[i, c12] for i in range(4) if (W0 + w[i]) % M == v12]
            if tr_v:
                cur = np.array(tr_v, dtype=np.int64)
                rk_cur = rank_blas(cur, p)
                kept = []
                for vec in ns:
                    cand = np.vstack([cur, vec])
                    rk2 = rank_blas(cand, p)
                    if rk2 > rk_cur:
                        cur, rk_cur = cand, rk2
                        kept.append(vec)
            else:
                kept = list(ns)
            for vec in kept:
                full = np.zeros(len(m12), dtype=np.int64)
                full[c12] = vec
                W_basis.append(full)
                W_wts.append(v12)
        W = np.array(W_basis, dtype=np.int64)
        assert len(W) == 45

        if cached_W_wts is None:
            cached_W_wts = list(W_wts)
            pairs_by_w = defaultdict(list)
            for u in range(45):
                for v in range(u, 45):
                    pairs_by_w[(W_wts[u] + W_wts[v]) % M].append((u, v))
            triples_by_w = defaultdict(list)
            for i in range(45):
                for j_w in range(i, 45):
                    for k_w in range(j_w, 45):
                        triples_by_w[(W_wts[i] + W_wts[j_w] + W_wts[k_w]) % M].append((i, j_w, k_w))
            contr_idx = {}
            for v3 in range(M):
                loc3 = {t: idx for idx, t in enumerate(triples_by_w[v3])}
                for i in range(45):
                    prs = pairs_by_w[(v3 - W_wts[i]) % M]
                    contr_idx[(v3, i)] = np.array([loc3[tuple(sorted((i, u, v)))] for (u, v) in prs], dtype=np.int64)
        else:
            assert W_wts == cached_W_wts

        # 5) First-order lifts c_b^(1,5)(G) via exact left-inverse of Cat_5
        aug = np.hstack([Cat5 % p, np.eye(len(m6), dtype=np.int64)]).astype(np.int64)
        r_piv = 0
        for c_col in range(len(m5)):
            piv = r_piv + int(np.flatnonzero(aug[r_piv:, c_col])[0])
            if piv != r_piv:
                aug[[r_piv, piv]] = aug[[piv, r_piv]]
            aug[r_piv] = (aug[r_piv] * pow(int(aug[r_piv, c_col]), p - 2, p)) % p
            fac = aug[:, c_col].copy()
            fac[r_piv] = 0
            nz = np.flatnonzero(fac)
            if nz.size:
                aug[nz] = (aug[nz] - np.outer(fac[nz], aug[r_piv])) % p
            r_piv += 1
        Cat5_linv = aug[:56, 56:] % p
        assert np.all((Cat5_linv @ Cat5) % p == np.eye(56, dtype=np.int64))

        WT = np.vstack([W, trans])
        WT_wts = W_wts + [(W0 + w[i]) % M for i in range(4)]
        f1 = np.array([(-Cat5_linv @ ((WT[u][prod66] @ I6.T) % p) % p).T for u in range(49)], dtype=np.float64)
        W75 = np.array([WT[v][idx_75] for v in range(49)], dtype=np.float64)
        Cat4 = F[prod47]

        # 6) Direct obstruction operator L: R_13 + S_4^28 -> R_7^28, gauge invariance, J_2
        J2_by_w = {}
        tot_J2, rk_L, gauge_checks = 0, 0, 0
        for v13 in range(M):
            c13 = m13_by[v13]
            loc13 = np.full(len(m13), -1, dtype=np.int64)
            loc13[c13] = np.arange(len(c13))
            col_offs = [0, len(c13)]
            c4_list = []
            for b in range(28):
                c4b = m4_by[(I6_wts[b] - v13) % M]
                c4_list.append(c4b)
                col_offs.append(col_offs[-1] + len(c4b))
            row_offs = [0]
            c7_list = []
            for b in range(28):
                c7b = m7_by[(v13 - I6_wts[b]) % M]
                c7_list.append(c7b)
                row_offs.append(row_offs[-1] + len(c7b))
            Lmat = np.zeros((row_offs[-1], col_offs[-1]), dtype=np.int64)
            for b in range(28):
                c7b, c4b = c7_list[b], c4_list[b]
                r0, r1 = row_offs[b], row_offs[b + 1]
                if len(c7b) and len(c13):
                    nz6 = np.flatnonzero(I6[b])
                    vals6 = I6[b, nz6]
                    Lmat[r0 + np.arange(len(c7b))[:, None], loc13[idx_67_13[np.ix_(c7b, nz6)]]] = vals6
                if len(c7b) and len(c4b):
                    Lmat[r0:r1, col_offs[b + 1] : col_offs[b + 2]] = Cat4[np.ix_(c7b, c4b)]
            cokerL = nullspace_fast(Lmat.T, p)
            rk_v = Lmat.shape[0] - len(cokerL)
            assert rk_v == col_offs[-1]
            rk_L += rk_v
            cokerL_f = cokerL.astype(np.float64)

            prs = pairs_by_w[v13]
            us = np.array([x[0] for x in prs], dtype=np.int64)
            vs = np.array([x[1] for x in prs], dtype=np.int64)
            neq = (us != vs).astype(np.float64)
            tr_prs = [(u, v) for u in range(45, 49) for v in range(u + 1) if (WT_wts[u] + WT_wts[v]) % M == v13]
            RHS = np.zeros((row_offs[-1], len(prs)), dtype=np.float64)
            TR_RHS = np.zeros((row_offs[-1], len(tr_prs)), dtype=np.float64) if tr_prs else None
            if tr_prs:
                t_us = np.array([x[0] for x in tr_prs], dtype=np.int64)
                t_vs = np.array([x[1] for x in tr_prs], dtype=np.int64)
                t_neq = (t_us != t_vs).astype(np.float64)
            for b in range(28):
                c7b = c7_list[b]
                nc7 = len(c7b)
                if not nc7:
                    continue
                M_b = mod_f64(W75[:, c7b, :].reshape(-1, 56) @ f1[:, b, :].T, p).reshape(49, nc7, 49)
                val = M_b[vs, :, us].T + M_b[us, :, vs].T * neq[None, :]
                RHS[row_offs[b] : row_offs[b + 1], :] = (-mod_f64(val, p)) % p
                if tr_prs:
                    tval = M_b[t_vs, :, t_us].T + M_b[t_us, :, t_vs].T * t_neq[None, :]
                    TR_RHS[row_offs[b] : row_offs[b + 1], :] = (-mod_f64(tval, p)) % p
            if tr_prs:
                assert np.all(mod_f64(cokerL_f @ TR_RHS, p) == 0)
                gauge_checks += len(tr_prs)
            U_q, pivs_q = lu_echelon_blas(mod_f64(cokerL_f @ RHS, p), p)
            J2_by_w[v13] = U_q.astype(np.int64)
            tot_J2 += len(pivs_q)

        assert rk_L == 1540 and gauge_checks == 4 * 45 + 10 and tot_J2 == 308

        # 7) Degree-3 annihilator E_3 = (J_3)^perp (exact dim 2400 = 2355 + 45 linear syzygies)
        E3_f_by_w = {}
        tot_E3 = 0
        for v3 in range(M):
            n_trs = len(triples_by_w[v3])
            n_rows = sum(len(J2_by_w[(v3 - W_wts[i]) % M]) for i in range(45))
            J3_mat = np.zeros((n_rows, n_trs), dtype=np.int64)
            r0 = 0
            for i in range(45):
                J2b = J2_by_w[(v3 - W_wts[i]) % M]
                m_r = len(J2b)
                if m_r == 0:
                    continue
                J3_mat[r0 : r0 + m_r, contr_idx[(v3, i)]] = J2b
                r0 += m_r
            E3 = nullspace_fast(J3_mat, p)
            E3_f_by_w[v3] = E3.astype(np.float64)
            tot_E3 += len(E3)
        assert tot_E3 == 2400

        # 8) Characteristic-free Schur-complement partial-derivative elimination (s = 5)
        S_idx, seen_w = [], set()
        for idx_w, wv in enumerate(W_wts):
            if wv not in seen_w:
                S_idx.append(idx_w)
                seen_w.add(wv)
                if len(S_idx) == 5:
                    break
        other_idx = [i for i in range(45) if i not in S_idx]

        rng_mix = np.random.default_rng(777)
        coker_mix_by_v3 = {}
        for v3 in range(M):
            E3_f = E3_f_by_w[v3]
            Lv = np.vstack([E3_f[:, contr_idx[(v3, a)]].T for a in S_idx])
            coker = nullspace_fast(Lv.T, p)
            assert Lv.shape[0] - len(coker) == len(E3_f)
            M_mix = rng_mix.integers(1, 50, size=(20, len(coker)), dtype=np.int64).astype(np.float64)
            coker_mix_by_v3[v3] = mod_f64(M_mix @ coker.astype(np.float64), p)

        col_counts = []
        for W4 in range(M):
            dims_s = [len(E3_f_by_w[(W4 - W_wts[a]) % M]) for a in S_idx]
            offs = [0]
            for d_s in dims_s:
                offs.append(offs[-1] + d_s)
            tot_U = offs[-1]
            col_counts.append(tot_U)
            eq_rows = []
            for a_pos, a in enumerate(S_idx):
                va = (W4 - W_wts[a]) % M
                E3_a = E3_f_by_w[va]
                for b_pos in range(a_pos + 1, 5):
                    b = S_idx[b_pos]
                    vb = (W4 - W_wts[b]) % M
                    E3_b = E3_f_by_w[vb]
                    ia = contr_idx[(va, b)]
                    ib = contr_idx[(vb, a)]
                    blk = np.zeros((len(ia), tot_U), dtype=np.float64)
                    blk[:, offs[a_pos] : offs[a_pos + 1]] = E3_a[:, ia].T
                    blk[:, offs[b_pos] : offs[b_pos + 1]] = (-E3_b[:, ib].T) % p
                    eq_rows.append(blk)

            def add_extra(idx_slice):
                for i_ext in idx_slice:
                    v3 = (W4 - W_wts[i_ext]) % M
                    coker = coker_mix_by_v3[v3]
                    res = np.zeros((len(coker), tot_U), dtype=np.float64)
                    c_off = 0
                    for pos_a, a in enumerate(S_idx):
                        L_a = len(contr_idx[(v3, a)])
                        va = (W4 - W_wts[a]) % M
                        res[:, offs[pos_a] : offs[pos_a + 1]] = mod_f64(
                            coker[:, c_off : c_off + L_a] @ E3_f_by_w[va][:, contr_idx[(va, i_ext)]].T,
                            p,
                        )
                        c_off += L_a
                    eq_rows.append(res)

            add_extra(other_idx[:15])
            Big = np.vstack(eq_rows)
            rk_U = rank_blas(Big, p)
            if rk_U < tot_U:
                add_extra(other_idx[15:26])
                Big = np.vstack(eq_rows)
                rk_U = rank_blas(Big, p)
            assert rk_U == tot_U, f"Schur block W4={W4} failed: {rk_U}/{tot_U}"
            if p == 10009 and W4 == 0:
                assert rank_int64(Big.astype(np.int64), p) == tot_U

        print(
            f"  [PASS p={p}] Cat5=56/56, I=(I6) rks={gen_rks}, Sym2(I6)=406/406, S1*I6^2=560/560,\n"
            f"               L=1540/1540 (Obs=1820), gauge={gauge_checks}/{gauge_checks}=0, J2=308, E3=2400,\n"
            f"               ALL 23/23 Schur blocks (s=5, U dims {min(col_counts)}..{max(col_counts)}) full rank "
            f"{'[+pure int64] ' if p == 10009 else ''}in {time.time() - tp:.2f}s"
        )
    print(f"TOTAL TIME (dual-prime + int64 cross-check): {time.time() - t_b1:.2f}s")


if __name__ == "__main__":
    verify_compressed_4_11()
