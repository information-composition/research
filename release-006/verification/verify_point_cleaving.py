#!/usr/bin/env python3
"""
Exact Verification Script for Information Composition Release 006 (Companion Paper):
  "Universal point-cleaving of even-degree compressed Gorenstein algebras,
   the quartic phase transition, and the positive-tangent boundary for connected sums"

All linear-algebraic certificates run in exact finite-field arithmetic modulo p
(p = 1000003, p = 10007 for fast int32 I^2 checks, and dual-prime p in {10007, 10009}
for the n = 6 all-21 cleaved cubic TNT certificate), where full rank of an integer
matrix mod p rigorously certifies full rank over Q and C.
"""

import time
from math import comb
import numpy as np

P = 1000003
P32 = 10007  # P32^2 = 1.0014e8 < 2^31 - 1 for exact int32 elimination

PASSED = 0


def check(cond, msg):
    global PASSED
    if not cond:
        raise AssertionError(f"FAILED: {msg}")
    PASSED += 1
    print(f"  [PASS #{PASSED:02d}] {msg}")


def mons(n, d):
    if d < 0:
        return []
    res = []

    def rec(idx, rem, cur):
        if idx == n - 1:
            res.append(tuple(cur + [rem]))
            return
        for a in range(rem + 1):
            rec(idx + 1, rem - a, cur + [a])

    rec(0, d, [])
    return res


def d_comp(n, j):
    k = j // 2
    if j % 2 == 0:
        return comb(n + k, k) + (comb(n + k - 1, k - 1) if k >= 1 else 0)
    return 2 * comb(n + k, k)


def dim_L_comp(n, j):
    return comb(n + j, j) - d_comp(n, j) + n


def rref_rank(A, p=P):
    M = (A % p).astype(np.int64 if p > 30000 else np.int32)
    R, C = M.shape
    row_idx = 0
    for col in range(C):
        if row_idx >= R:
            break
        nz = np.nonzero(M[row_idx:, col])[0]
        if len(nz) == 0:
            continue
        piv = row_idx + int(nz[0])
        if piv != row_idx:
            tmp = M[row_idx].copy()
            M[row_idx] = M[piv]
            M[piv] = tmp
        inv = pow(int(M[row_idx, col]), p - 2, p)
        M[row_idx, col:] = (M[row_idx, col:] * inv) % p
        if row_idx + 1 < R:
            sub = M[row_idx + 1 :, col]
            mask = sub != 0
            if np.any(mask):
                M[row_idx + 1 :][mask, col:] = (
                    M[row_idx + 1 :][mask, col:] - np.outer(sub[mask], M[row_idx, col:])
                ) % p
        row_idx += 1
    return row_idx


def rref_null(A, p=P):
    dtype = np.int64 if p > 30000 else np.int32
    M = (A % p).astype(dtype)
    R, C = M.shape
    piv_cols = []
    row_idx = 0
    for col in range(C):
        if row_idx >= R:
            break
        nz = np.nonzero(M[row_idx:, col])[0]
        if len(nz) == 0:
            continue
        piv = row_idx + int(nz[0])
        if piv != row_idx:
            tmp = M[row_idx].copy()
            M[row_idx] = M[piv]
            M[piv] = tmp
        inv = pow(int(M[row_idx, col]), p - 2, p)
        M[row_idx, col:] = (M[row_idx, col:] * inv) % p
        sub = M[:, col]
        mask = sub != 0
        mask[row_idx] = False
        if np.any(mask):
            M[mask, col:] = (M[mask, col:] - np.outer(sub[mask], M[row_idx, col:])) % p
        piv_cols.append(col)
        row_idx += 1
    free_cols = [c for c in range(C) if c not in piv_cols]
    N = np.zeros((len(free_cols), C), dtype=dtype)
    for idx_f, fc in enumerate(free_cols):
        N[idx_f, fc] = 1
        for i, pc in enumerate(piv_cols):
            if M[i, fc] != 0:
                N[idx_f, pc] = (p - M[i, fc]) % p
    return len(piv_cols), N


def inv_mod(A, p=P):
    N = A.shape[0]
    M = np.hstack([(A % p).astype(np.int64), np.eye(N, dtype=np.int64)])
    for col in range(N):
        nz = np.nonzero(M[col:, col])[0]
        assert len(nz) > 0, "Matrix is singular mod p!"
        piv = col + int(nz[0])
        if piv != col:
            tmp = M[col].copy()
            M[col] = M[piv]
            M[piv] = tmp
        inv = pow(int(M[col, col]), p - 2, p)
        M[col, col:] = (M[col, col:] * inv) % p
        sub = M[:, col]
        mask = sub != 0
        mask[col] = False
        if np.any(mask):
            M[mask, col:] = (M[mask, col:] - np.outer(sub[mask], M[col, col:])) % p
    return M[:, N:]


def ell_pow_vec(mk, v, p=P):
    out = np.ones(len(mk), dtype=np.int64)
    for idx, m in enumerate(mk):
        c = 1
        for vi, mi in zip(v, m):
            if mi:
                c = (c * pow(int(vi) % p, mi, p)) % p
        out[idx] = c
    return out


def ell_pow_deriv_vec(mk, v, var_i, p=P):
    out = np.zeros(len(mk), dtype=np.int64)
    for idx, m in enumerate(mk):
        if m[var_i] == 0:
            continue
        c = m[var_i]
        for j, (vi, mi) in enumerate(zip(v, m)):
            e = mi - (1 if j == var_i else 0)
            if e:
                c = (c * pow(int(vi) % p, e, p)) % p
        out[idx] = c % p
    return out


def ell_pow_dict(n, v, deg, p=P):
    res = {}
    for m in mons(n, deg):
        c = 1
        for vi, mi in zip(v, m):
            if mi:
                c = (c * pow(int(vi) % p, mi, p)) % p
        if c:
            res[m] = c
    return res


def apolar_len_and_H_dp(n, F_dict, max_deg, p=P):
    all_m = []
    for d in range(max_deg + 1):
        all_m.extend(mons(n, d))
    all_m_desc = []
    for d in range(max_deg, -1, -1):
        all_m_desc.extend(mons(n, d))
    idx = {m: i for i, m in enumerate(all_m_desc)}
    deg_of_col = [sum(m) for m in all_m_desc]
    pivots = {}
    for h in all_m:
        row = {}
        for m, c in F_dict.items():
            if c == 0:
                continue
            ok = True
            diff = []
            for a, b in zip(h, m):
                if a > b:
                    ok = False
                    break
                diff.append(b - a)
            if ok:
                j = idx[tuple(diff)]
                row[j] = (row.get(j, 0) + c) % p
        while row:
            col = min(row.keys())
            val = row[col]
            if val == 0:
                del row[col]
                continue
            if col not in pivots:
                inv = pow(val, p - 2, p)
                pivots[col] = {c: (v * inv) % p for c, v in row.items()}
                break
            else:
                prow = pivots[col]
                for c, pv in prow.items():
                    nv = (row.get(c, 0) - val * pv) % p
                    if nv:
                        row[c] = nv
                    elif c in row:
                        del row[c]
    counts = [0] * (max_deg + 1)
    for col in pivots:
        counts[deg_of_col[col]] += 1
    return len(pivots), counts


def fast_echelon32(rows, p=P32):
    M = (rows % p).astype(np.int32)
    R, C = M.shape
    piv_cols = []
    row_idx = 0
    for col in range(C):
        if row_idx >= R:
            break
        nz = np.nonzero(M[row_idx:, col])[0]
        if len(nz) == 0:
            continue
        piv = row_idx + int(nz[0])
        if piv != row_idx:
            tmp = M[row_idx].copy()
            M[row_idx] = M[piv]
            M[piv] = tmp
        inv = pow(int(M[row_idx, col]), p - 2, p)
        M[row_idx, col:] = (M[row_idx, col:] * inv) % p
        if row_idx + 1 < R:
            sub = M[row_idx + 1 :, col]
            mask = sub != 0
            if np.any(mask):
                M[row_idx + 1 :][mask, col:] = (
                    M[row_idx + 1 :][mask, col:] - np.outer(sub[mask], M[row_idx, col:])
                ) % p
        piv_cols.append(col)
        row_idx += 1
    return piv_cols, M[:row_idx]


def fast_tangent_dim32(n, F_dict, max_deg, D, p=P32):
    all_m_I = []
    for d in range(max_deg + 1):
        all_m_I.extend(mons(n, d))
    idx_I = {m: i for i, m in enumerate(all_m_I)}
    M_I = len(all_m_I)
    A = np.zeros((M_I, M_I), dtype=np.int32)
    for col, h in enumerate(all_m_I):
        for m, c in F_dict.items():
            if c == 0:
                continue
            ok = True
            diff = []
            for a, b in zip(h, m):
                if a > b:
                    ok = False
                    break
                diff.append(b - a)
            if ok:
                A[idx_I[tuple(diff)], col] = (A[idx_I[tuple(diff)], col] + c) % p
    d_len, Null = rref_null(A, p=p)
    all_m_I1 = []
    for d in range(max_deg + 2):
        all_m_I1.extend(mons(n, d))
    idx_I1 = {m: i for i, m in enumerate(all_m_I1)}
    M_I1 = len(all_m_I1)
    shift_I1 = np.full((n, M_I), -1, dtype=np.int32)
    for i, m in enumerate(all_m_I):
        for kv in range(n):
            nm = list(m)
            nm[kv] += 1
            shift_I1[kv, i] = idx_I1[tuple(nm)]
    mI_list = []
    for kv in range(n):
        mat = np.zeros((Null.shape[0], M_I1), dtype=np.int32)
        mat[:, shift_I1[kv]] = Null
        mI_list.append(mat)
    pcols_mI, mat_mI = fast_echelon32(np.vstack(mI_list), p=p)
    Null_emb = np.zeros((Null.shape[0], M_I1), dtype=np.int32)
    Null_emb[:, :M_I] = Null
    deg_top_mons = mons(n, max_deg + 1)
    top_mat = np.zeros((len(deg_top_mons), M_I1), dtype=np.int32)
    for i, m in enumerate(deg_top_mons):
        top_mat[i, idx_I1[m]] = 1
    cand = np.vstack([Null_emb, top_mat])
    for i, c in enumerate(pcols_mI):
        mask = cand[:, c] != 0
        if np.any(mask):
            cand[mask, c:] = (cand[mask, c:] - np.outer(cand[mask, c], mat_mI[i, c:])) % p
    _, cand_basis = fast_echelon32(cand, p=p)
    min_gens = []
    for i in range(cand_basis.shape[0]):
        nz = np.nonzero(cand_basis[i])[0]
        min_gens.append({all_m_I1[c]: int(cand_basis[i, c]) for c in nz})

    all_m_D = []
    for deg in range(D + 1):
        all_m_D.extend(mons(n, deg))
    idx_D = {m: i for i, m in enumerate(all_m_D)}
    M_D = len(all_m_D)
    shift_D = np.full((n, M_D), -1, dtype=np.int32)
    for i, m in enumerate(all_m_D):
        if sum(m) < D:
            for kv in range(n):
                nm = list(m)
                nm[kv] += 1
                shift_D[kv, i] = idx_D[tuple(nm)]
    ng = len(min_gens)
    prod_rows = []
    for a in range(ng):
        ga = min_gens[a]
        for b in range(a, ng):
            gb = min_gens[b]
            row = np.zeros(M_D, dtype=np.int32)
            any_nz = False
            for ma, ca in ga.items():
                da = sum(ma)
                for mb, cb in gb.items():
                    if da + sum(mb) <= D:
                        c_idx = idx_D[tuple(x + y for x, y in zip(ma, mb))]
                        row[c_idx] = (row[c_idx] + ca * cb) % p
                        any_nz = True
            if any_nz:
                prod_rows.append(row)
    pcols, pmat = fast_echelon32(np.array(prod_rows, dtype=np.int32), p=p)
    frontier = pmat
    while frontier.shape[0] > 0:
        next_batches = []
        for kv in range(n):
            valid = shift_D[kv] != -1
            mat = np.zeros((frontier.shape[0], M_D), dtype=np.int32)
            mat[:, shift_D[kv, valid]] = frontier[:, valid]
            next_batches.append(mat)
        cand = np.vstack(next_batches)
        for i, c in enumerate(pcols):
            mask = cand[:, c] != 0
            if np.any(mask):
                cand[mask, c:] = (cand[mask, c:] - np.outer(cand[mask, c], pmat[i, c:])) % p
        nz_rows = np.any(cand != 0, axis=1)
        if not np.any(nz_rows):
            break
        new_pcols, new_pmat = fast_echelon32(cand[nz_rows], p=p)
        if len(new_pcols) == 0:
            break
        pcols = pcols + new_pcols
        pmat = np.vstack([pmat, new_pmat])
        frontier = new_pmat
    pcol_set = set(pcols)
    mD_in = all(idx_D[m] in pcol_set for m in mons(n, D))
    return d_len, (M_D - len(pcols)) - d_len, ng, mD_in


# ==============================================================================
# BLOCK 1: Theorem A (Pointwise Tangent Excess, Exact T^1 at j=4, Yoneda Veronese Nullcone)
# ==============================================================================
def verify_block_1():
    print("\n=== BLOCK 1: Theorem A (Pointwise Tangent Excess, T^1 at j=4, Veronese Nullcone) ===")
    for n, k, D in [(3, 2, 7), (4, 2, 7), (3, 3, 9)]:
        j = 2 * k
        dc = d_comp(n, j)
        L = dim_L_comp(n, j)
        exc_lb = comb(n + j, j + 1) - n
        rng = np.random.default_rng(100 + 10 * n + k)
        F_inhom = {}
        for deg in range(1, j + 1):
            for m in mons(n, deg):
                F_inhom[m] = int(rng.integers(1, P32))
        d_len, dimT, _, mD = fast_tangent_dim32(n, F_inhom, j, D, p=P32)
        check(
            d_len == dc and mD and dimT >= L + exc_lb,
            f"Inhomogeneous (n={n}, j={j}): len={d_len}=={dc}, dimT={dimT} >= {L}+{exc_lb}={L+exc_lb}, m^{D} in I^2",
        )
        if j == 4:
            check(
                dimT == L + exc_lb,
                f"Quartic exact equality (n={n}, j=4): dimT={dimT} == dimL + comb(n+4,5)-n = {L+exc_lb}",
            )

    for n in [3, 4, 5]:
        m1, m3, m4, m6 = [mons(n, d) for d in (1, 3, 4, 6)]
        idx4 = {m: i for i, m in enumerate(m4)}
        idx6 = {m: i for i, m in enumerate(m6)}
        F_sym = np.zeros(len(m4), dtype=np.int64)
        for i in range(n):
            m = [0] * n
            m[i] = 4
            F_sym[idx4[tuple(m)]] = 2
            for j2 in range(i + 1, n):
                m = [0] * n
                m[i] = 2
                m[j2] = 2
                F_sym[idx4[tuple(m)]] = 1
        C3s = np.array([[F_sym[idx4[tuple(x + y for x, y in zip(a, b))]] for a in m3] for b in m1], dtype=np.int64)
        _, I3s = rref_null(C3s)
        rows6 = []
        for a in range(I3s.shape[0]):
            nza = np.nonzero(I3s[a])[0]
            for b in range(a, I3s.shape[0]):
                nzb = np.nonzero(I3s[b])[0]
                row = np.zeros(len(m6), dtype=np.int64)
                for ia in nza:
                    for ib in nzb:
                        s = tuple(x + y for x, y in zip(m3[ia], m3[ib]))
                        row[idx6[s]] = (row[idx6[s]] + int(I3s[a, ia]) * int(I3s[b, ib])) % P
                rows6.append(row)
        rk6s = rref_rank(np.array(rows6, dtype=np.int64))
        check(
            rk6s == len(m6),
            f"Symmetric quartic witness n={n}: (I_3)^2 == S_6 ({rk6s}/{len(m6)}), certifying I^2 = m^6 and T^1_{{<=-2}} = 0",
        )

    expected_ver_rk = {3: 0, 4: 12, 5: 25}
    for n in [3, 4, 5]:
        rng = np.random.default_rng(42)
        m1, m2, m3, m4, m5 = [mons(n, d) for d in range(1, 6)]
        idx2 = {m: i for i, m in enumerate(m2)}
        idx3 = {m: i for i, m in enumerate(m3)}
        idx4 = {m: i for i, m in enumerate(m4)}
        idx5 = {m: i for i, m in enumerate(m5)}
        d1, d2, d3, d4, d5 = len(m1), len(m2), len(m3), len(m4), len(m5)
        F0 = rng.integers(1, P, size=d4, dtype=np.int64)
        C2 = np.array([[F0[idx4[tuple(x + y for x, y in zip(a, b))]] for b in m2] for a in m2], dtype=np.int64)
        C2inv = inv_mod(C2)
        C3 = np.array([[F0[idx4[tuple(x + y for x, y in zip(a, b))]] for a in m3] for b in m1], dtype=np.int64)
        _, I3 = rref_null(C3)
        r3 = I3.shape[0]
        m6 = mons(n, 6)
        idx6 = {m: i for i, m in enumerate(m6)}
        I3sq = []
        for a in range(r3):
            nza = np.nonzero(I3[a])[0]
            for b in range(a, r3):
                nzb = np.nonzero(I3[b])[0]
                row = np.zeros(len(m6), dtype=np.int64)
                for ia in nza:
                    ma = m3[ia]
                    ca = int(I3[a, ia])
                    for ib in nzb:
                        row[idx6[tuple(x + y for x, y in zip(ma, m3[ib]))]] = (
                            row[idx6[tuple(x + y for x, y in zip(ma, m3[ib]))]] + ca * int(I3[b, ib])
                        ) % P
                I3sq.append(row)
        rk6 = rref_rank(np.array(I3sq, dtype=np.int64))
        check(rk6 == len(m6), f"Quartic n={n}: Sym^2(I_3) -> S_6 surjective ({rk6}/{len(m6)}), so T^1_{{<=-2}}=0")

        M_syz = np.zeros((d4, n * r3), dtype=np.int64)
        for a in range(r3):
            nz = np.nonzero(I3[a])[0]
            for k in range(n):
                col = k * r3 + a
                for j in nz:
                    m = list(m3[j])
                    m[k] += 1
                    M_syz[idx4[tuple(m)], col] = I3[a, j]
        _, Syz = rref_null(M_syz)
        b24 = Syz.shape[0]
        Syz3 = Syz.reshape(b24, n, r3)
        kl_to_2 = np.zeros((n, n), dtype=np.int64)
        for k in range(n):
            for l in range(n):
                m = [0] * n
                m[k] += 1
                m[l] += 1
                kl_to_2[k, l] = idx2[tuple(m)]
        Cob = np.zeros((b24 * d2, r3 * n), dtype=np.int64)
        for s_idx in range(b24):
            for k in range(n):
                for l in range(n):
                    row = s_idx * d2 + kl_to_2[k, l]
                    Cob[row, l::n] = (Cob[row, l::n] + Syz3[s_idx, k, :]) % P
        _, Cob_left_null = rref_null(Cob.T)

        def get_u(G):
            M_G = np.zeros((d2, d3), dtype=np.int64)
            for r, mr in enumerate(m2):
                for j3, m3j in enumerate(m3):
                    M_G[r, j3] = G[idx5[tuple(x + y for x, y in zip(mr, m3j))]]
            return ((I3 @ M_G.T) % P @ C2inv.T) % P, M_G

        def yoneda_pair(G, H):
            UG, MG = get_u(G)
            UH, MH = get_u(H)
            phi1G = np.zeros((b24, d3), dtype=np.int64)
            phi1H = np.zeros((b24, d3), dtype=np.int64)
            for k in range(n):
                Sk = Syz3[:, k, :]
                SGk = (Sk @ UG) % P
                SHk = (Sk @ UH) % P
                for r, mr in enumerate(m2):
                    nm = list(mr)
                    nm[k] += 1
                    j3 = idx3[tuple(nm)]
                    phi1G[:, j3] = (phi1G[:, j3] + SGk[:, r]) % P
                    phi1H[:, j3] = (phi1H[:, j3] + SHk[:, r]) % P
            val_R2 = (phi1G @ MH.T + phi1H @ MG.T) % P
            val_S2 = (val_R2 @ C2inv.T) % P
            return (Cob_left_null @ val_S2.reshape(-1)) % P

        T1 = np.zeros(d5, dtype=np.int64)
        for j4, m4j in enumerate(m4):
            nm = list(m4j)
            nm[0] += 1
            T1[idx5[tuple(nm)]] = (m4j[0] + 1) * F0[j4] % P
        G_rand = rng.integers(1, P, size=d5, dtype=np.int64)
        v_rand = [int(x) for x in rng.integers(1, 50, size=n)]
        V5 = ell_pow_vec(m5, v_rand)
        check(
            int(np.max(yoneda_pair(T1, G_rand))) == 0 and int(np.max(yoneda_pair(V5, V5))) == 0,
            f"Quartic n={n}: mu_2(translation, rand)=0 and mu_2((v.y)^(5), (v.y)^(5))=0 on Veronese",
        )
        Y15 = np.zeros(d5, dtype=np.int64)
        Y15[idx5[(5,) + (0,) * (n - 1)]] = 1
        J_ver = np.zeros((Cob_left_null.shape[0], d5), dtype=np.int64)
        for j5 in range(d5):
            Ej = np.zeros(d5, dtype=np.int64)
            Ej[j5] = 1
            J_ver[:, j5] = yoneda_pair(Y15, Ej)
        rk_v = rref_rank(J_ver)
        check(
            rk_v == expected_ver_rk[n],
            f"Quartic n={n}: rank(d mu_2 at y_1^(5)) = {rk_v} == {expected_ver_rk[n]}",
        )


# ==============================================================================
# BLOCK 2: Theorem B (Universal Point-Cleaving & Isotropic-Catalecticant Deformations)
# ==============================================================================
def verify_block_2():
    print("\n=== BLOCK 2: Theorem B (Universal Point-Cleaving & Isotropic Deformations) ===")
    for n, k in [(2, 2), (3, 2), (4, 2), (5, 2), (3, 3), (4, 3), (3, 4)]:
        j = 2 * k
        dc = d_comp(n, j)
        rng = np.random.default_rng(100 * n + k)
        mk = mons(n, k)
        mj = mons(n, j)
        idxk = {m: i for i, m in enumerate(mk)}
        F0 = {m: int(rng.integers(1, P)) for m in mj}
        F0_in = dict(F0)
        for deg in range(1, j):
            for m in mons(n, deg):
                F0_in[m] = int(rng.integers(1, P))
        C = np.array([[F0[tuple(x + y for x, y in zip(a, b))] for b in mk] for a in mk], dtype=np.int64)
        Cinv = inv_mod(C)
        i0 = idxk[(k,) + (0,) * (n - 1)]
        alpha = int(Cinv[i0, i0])
        assert alpha != 0
        inv_a = pow(alpha, P - 2, P)
        t_val = 7
        inv_t = pow(t_val, P - 2, P)
        Fp_hom = dict(F0)
        Fp_in = dict(F0_in)
        for mdeg in range(j + 1):
            mon = (mdeg,) + (0,) * (n - 1)
            sub = pow(inv_a, j + 1 - mdeg, P) * pow(inv_t, j - mdeg, P) % P
            Fp_hom[mon] = (Fp_hom.get(mon, 0) - sub) % P
            Fp_in[mon] = (Fp_in.get(mon, 0) - sub) % P
        l0, _ = apolar_len_and_H_dp(n, F0, j)
        l_hom, _ = apolar_len_and_H_dp(n, Fp_hom, j)
        l_in, _ = apolar_len_and_H_dp(n, Fp_in, j)
        check(
            l0 == dc and l_hom == dc - 1 and l_in == dc - 1,
            f"1-pt cleaving (n={n}, j={j}, d={dc}): len(F0)={l0}, len(F'_t hom)={l_hom}, len(F'_t inhom)={l_in}",
        )

    def test_iso(n, k, W_mons, G_dict, label, seed=7):
        j = 2 * k
        dc = d_comp(n, j)
        rng = np.random.default_rng(seed)
        mk = mons(n, k)
        mj = mons(n, j)
        idxk = {m: i for i, m in enumerate(mk)}
        idxj = {m: i for i, m in enumerate(mj)}
        W_idx = set(idxk[m] for m in W_mons)
        Wperp_idx = [i for i in range(len(mk)) if i not in W_idx]
        r = len(W_mons)
        U = np.zeros((r, len(mk)), dtype=np.int64)
        for a in range(r):
            for col in Wperp_idx:
                U[a, col] = int(rng.integers(1, P))
        eqs = []
        for a in range(r):
            for m_out in Wperp_idx:
                row = np.zeros(len(mj), dtype=np.int64)
                mo = mk[m_out]
                for col in Wperp_idx:
                    s = tuple(x + y for x, y in zip(mo, mk[col]))
                    row[idxj[s]] = (row[idxj[s]] + U[a, col]) % P
                eqs.append(row)
        _, Null = rref_null(np.array(eqs, dtype=np.int64))
        F0_vec = (rng.integers(1, P, size=Null.shape[0], dtype=np.int64) @ Null) % P
        F0 = {mj[i]: int(F0_vec[i]) for i in range(len(mj))}
        C = np.array([[F0_vec[idxj[tuple(x + y for x, y in zip(a, b))]] for b in mk] for a in mk], dtype=np.int64)
        rkC = rref_rank(C)
        F_def = dict(F0)
        for m, c in G_dict.items():
            F_def[m] = (F_def.get(m, 0) + c) % P
        l0, _ = apolar_len_and_H_dp(n, F0, j + 1)
        l1, H1 = apolar_len_and_H_dp(n, F_def, j + 1)
        check(
            rkC == len(mk) and l0 == dc and l1 == dc,
            f"Isotropic deform [{label}] (n={n}, j={j}): rkCat={rkC}/{len(mk)}, len={l1}=={dc}, H={H1}",
        )

    test_iso(4, 2, [(2, 0, 0, 0)], {(5, 0, 0, 0): 1}, "r=1 power n=4")
    test_iso(4, 2, [(2, 0, 0, 0), (0, 2, 0, 0)], {(5, 0, 0, 0): 1, (0, 5, 0, 0): 1}, "r=2 powers n=4")
    test_iso(4, 2, [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0)], {(5, 0, 0, 0): 1, (0, 5, 0, 0): 1, (0, 0, 5, 0): 1}, "r=3 powers n=4")
    test_iso(4, 2, [(2, 0, 0, 0), (1, 1, 0, 0), (0, 2, 0, 0)], {(5 - s, s, 0, 0): s + 3 for s in range(6)}, "binary quintic n=4")
    test_iso(4, 2, [(2, 0, 0, 0), (1, 1, 0, 0)], {(4, 1, 0, 0): 1}, "Veronese tangent y1^4 y2 n=4")
    test_iso(5, 2, [(2, 0, 0, 0, 0), (0, 2, 0, 0, 0), (0, 0, 2, 0, 0), (0, 0, 0, 2, 0)],
             {(5, 0, 0, 0, 0): 1, (0, 5, 0, 0, 0): 1, (0, 0, 5, 0, 0): 1, (0, 0, 0, 5, 0): 1}, "r=4 powers n=5")

    for n, r, expected_T, D_cond in [
        (3, 1, 42, 10),
        (4, 1, 94, 8),
        (4, 2, 85, 8),
        (4, 3, 80, 9),
        (5, 1, 200, 8),
    ]:
        mk, mj = mons(n, 2), mons(n, 4)
        idxj = {m: i for i, m in enumerate(mj)}
        dc = d_comp(n, 4)
        rng = np.random.default_rng(11)
        W_mons = [tuple(2 if j2 == a else 0 for j2 in range(n)) for a in range(r)]
        W_idx = set(mk.index(m) for m in W_mons)
        Wperp_idx = [i for i in range(len(mk)) if i not in W_idx]
        U = np.zeros((r, len(mk)), dtype=np.int64)
        for a in range(r):
            for col in Wperp_idx:
                U[a, col] = int(rng.integers(1, P32))
        eqs = []
        for a in range(r):
            for m_out in Wperp_idx:
                row = np.zeros(len(mj), dtype=np.int64)
                for col in Wperp_idx:
                    s = tuple(x + y for x, y in zip(mk[m_out], mk[col]))
                    row[idxj[s]] = (row[idxj[s]] + U[a, col]) % P32
                eqs.append(row)
        _, Null = rref_null(np.array(eqs, dtype=np.int64), p=P32)
        F0_vec = (rng.integers(1, P32, size=Null.shape[0], dtype=np.int64) @ Null) % P32
        F_def = {mj[i]: int(F0_vec[i]) for i in range(len(mj))}
        for a in range(r):
            F_def[tuple(5 if j2 == a else 0 for j2 in range(n))] = 1
        d_len, dimT, _, mD = fast_tangent_dim32(n, F_def, 5, D_cond, p=P32)
        check(
            d_len == dc and mD and dimT == expected_T,
            f"Tangent drop n={n}, j=4, r={r}: d={d_len}=={dc}, dim_T={dimT} == {expected_T} (m^{D_cond} in I^2)",
        )


# ==============================================================================
# BLOCK 3: Theorem C (Residue Smoothing, Terracini Dominance, & Exact n=7 Cleaving Certificate)
# ==============================================================================
def verify_block_3():
    print("\n=== BLOCK 3: Theorem C (Residue Smoothing, Quartic Smoothability, & n=7 Certificate) ===")
    for n, j in [(2, 4), (3, 3), (4, 4), (5, 4), (6, 4), (6, 3), (4, 6), (5, 6)]:
        d = n * (j - 1) + 2
        a = [i + 1 for i in range(n)]
        u = [n + 1 + r for r in range(d)]
        w = []
        for r in range(d):
            num = 1
            for ai in a:
                num = (num * pow((u[r] - ai) % P, j - 1, P)) % P
            den = 1
            for s in range(d):
                if s != r:
                    den = (den * (u[r] - u[s])) % P
            w.append((-num * pow(den, P - 2, P)) % P)
        expected = []
        for i in range(n):
            ci = 1
            for l in range(n):
                if l != i:
                    ci = (ci * pow((a[i] - a[l]) % P, j - 1, P)) % P
            Pai = 1
            for r in range(d):
                Pai = (Pai * (a[i] - u[r])) % P
            expected.append((ci * pow(Pai, P - 2, P)) % P)
        inv_ua = [[pow((u[r] - a[i]) % P, P - 2, P) for i in range(n)] for r in range(d)]
        max_err = 0
        for deg in range(j + 1):
            for alpha in mons(n, deg):
                val = 0
                for r in range(d):
                    term = w[r]
                    for i, e in enumerate(alpha):
                        if e:
                            term = (term * pow(inv_ua[r][i], e, P)) % P
                    val = (val + term) % P
                if deg < j:
                    max_err = max(max_err, val)
                else:
                    target = expected[alpha.index(j)] if max(alpha) == j else 0
                    max_err = max(max_err, (val - target) % P)
        check(max_err == 0, f"Residue smoothing A(y_1^({j})+...+y_{n}^({j})) (d={d}): exact error={max_err}")

    for n in [4, 5, 6]:
        M = comb(n + 1, 2)
        m2 = mons(n, 2)
        m4 = mons(n, 4)
        idx4 = {m: i for i, m in enumerate(m4)}
        rng = np.random.default_rng(10 + n)
        ws = [tuple(int(x) for x in rng.integers(1, 50, size=n)) for _ in range(M)]
        rows = []
        for w in ws:
            for i in range(n):
                row = np.zeros(len(m4), dtype=np.int64)
                for m in m4:
                    if m[i] == 0:
                        continue
                    c = m[i]
                    for kv in range(n):
                        e = m[kv] - (1 if kv == i else 0)
                        if e:
                            c = (c * pow(w[kv], e, P)) % P
                    row[idx4[m]] = c % P
                rows.append(row)
        rk_terr = rref_rank(np.array(rows, dtype=np.int64))
        check(
            rk_terr == len(m4),
            f"Alexander-Hirschowitz Terracini rank n={n}, M={M}: {rk_terr}/{len(m4)} (generic quartic has Waring rank <= {M})",
        )
        B = np.array([ell_pow_vec(m2, w) for w in ws], dtype=np.int64).T
        rkB = rref_rank(B)
        r_cleave = M - n
        rk_rem = rref_rank(np.array(ws[r_cleave:], dtype=np.int64))
        F_rem_t = {}
        for w in ws[r_cleave:]:
            for m, c in ell_pow_dict(n, w, 4).items():
                F_rem_t[m] = (F_rem_t.get(m, 0) + c) % P
        inv_t = pow(3, P - 2, P)
        for w in ws[:r_cleave]:
            for mdeg in range(4):
                sc = pow(inv_t, 4 - mdeg, P)
                for m, c in ell_pow_dict(n, w, mdeg).items():
                    F_rem_t[m] = (F_rem_t.get(m, 0) - sc * c) % P
        l_rem, _ = apolar_len_and_H_dp(n, F_rem_t, 4)
        check(
            rkB == M and rk_rem == n and l_rem == 3 * n + 2,
            f"Simultaneous {r_cleave}-pt cleaving n={n}: rkB={rkB}/{M}, rk_rem={rk_rem}/{n}, len(F'_t)={l_rem}==3n+2={3*n+2}",
        )
        cs = [int(x) for x in rng.integers(1, 500, size=M)]
        F_cub = {}
        for w, cj in zip(ws, cs):
            inv_cj = pow((3 * cj) % P, P - 2, P)
            for mdeg in range(4):
                sc = pow(inv_cj, 4 - mdeg, P)
                for m, c in ell_pow_dict(n, w, mdeg).items():
                    F_cub[m] = (F_cub.get(m, 0) - sc * c) % P
        l_cub, _ = apolar_len_and_H_dp(n, F_cub, 3)
        check(
            l_cub == 2 * n + 2,
            f"All-{M} cleaving n={n}: residual cubic len(F''_t)={l_cub}==2n+2={2*n+2}",
        )

    for n, exp_T_rem, D_rem in [(4, 56, 8), (5, 85, 7), (6, 112, 6)]:
        M = comb(n + 1, 2)
        r_cl = M - n
        rng = np.random.default_rng(10 + n)
        ws = [tuple(int(x) for x in rng.integers(1, 50, size=n)) for _ in range(r_cl)]
        ws += [tuple(1 if j2 == i else 0 for j2 in range(n)) for i in range(n)]
        F_rem = {}
        for i in range(n):
            m = [0] * n
            m[i] = 4
            F_rem[tuple(m)] = 1
        inv_t = pow(3, P32 - 2, P32)
        for w in ws[:r_cl]:
            for mdeg in range(4):
                sc = pow(inv_t, 4 - mdeg, P32)
                for m, c in ell_pow_dict(n, w, mdeg, p=P32).items():
                    F_rem[m] = (F_rem.get(m, 0) - sc * c) % P32
        l_r, dimT_r, ng_r, mD_r = fast_tangent_dim32(n, F_rem, 4, D_rem, p=P32)
        check(
            l_r == 3 * n + 2 and mD_r and dimT_r == exp_T_rem,
            f"Residual {r_cl}-pt cleaved F'_t (n={n}, len={l_r}): dim_T={dimT_r} == {exp_T_rem} (vs n*len={n*l_r}, ng={ng_r}, m^{D_rem} in I^2)",
        )

    n6 = 6
    m1_6, m2_6, m3_6, m4_6, m5_6 = [mons(n6, d) for d in (1, 2, 3, 4, 5)]
    idx3_6 = {m: i for i, m in enumerate(m3_6)}
    idx4_6 = {m: i for i, m in enumerate(m4_6)}
    idx5_6 = {m: i for i, m in enumerate(m5_6)}
    rng6 = np.random.default_rng(16)
    ws6 = [tuple(int(x) for x in rng6.integers(1, 50, size=n6)) for _ in range(21)]
    cs6 = [int(x) for x in rng6.integers(1, 500, size=21)]
    for p_loc in (10007, 10009):
        B6 = np.array([ell_pow_vec(m2_6, w, p=p_loc) for w in ws6], dtype=np.int64).T
        T6 = np.array([ell_pow_deriv_vec(m4_6, w, i, p=p_loc) for w in ws6 for i in range(n6)], dtype=np.int64)
        G3_6 = np.zeros(len(m3_6), dtype=np.int64)
        for w, cj in zip(ws6, cs6):
            G3_6 = (G3_6 - pow(cj, p_loc - 2, p_loc) * ell_pow_vec(m3_6, w, p=p_loc)) % p_loc
        C1_6 = np.array(
            [[G3_6[idx3_6[tuple(x + y for x, y in zip(a, b))]] for b in m2_6] for a in m1_6],
            dtype=np.int64,
        )
        rkC1_6, I2_6 = rref_null(C1_6, p=p_loc)
        rows4_6 = []
        for a in range(I2_6.shape[0]):
            nza = np.nonzero(I2_6[a])[0]
            for b in range(a, I2_6.shape[0]):
                nzb = np.nonzero(I2_6[b])[0]
                row = np.zeros(len(m4_6), dtype=np.int64)
                for ia in nza:
                    for ib in nzb:
                        s = tuple(x + y for x, y in zip(m2_6[ia], m2_6[ib]))
                        row[idx4_6[s]] = (row[idx4_6[s]] + int(I2_6[a, ia]) * int(I2_6[b, ib])) % p_loc
                rows4_6.append(row)
        M4_6 = np.array(rows4_6, dtype=np.int32)
        pcols4_6, piv4_6 = fast_echelon32(M4_6, p=p_loc)
        rk4_6 = len(pcols4_6)
        rows5_6 = []
        for r_i in range(piv4_6.shape[0]):
            nz = np.nonzero(piv4_6[r_i])[0]
            for kv in range(n6):
                row = np.zeros(len(m5_6), dtype=np.int32)
                for ia in nz:
                    nm = list(m4_6[ia])
                    nm[kv] += 1
                    row[idx5_6[tuple(nm)]] = piv4_6[r_i, ia]
                rows5_6.append(row)
        rk5_6 = rref_rank(np.array(rows5_6, dtype=np.int32), p=p_loc)
        check(
            rref_rank(B6, p=p_loc) == 21
            and rref_rank(T6, p=p_loc) == 126
            and rkC1_6 == 6
            and rk4_6 == 120
            and rk5_6 == 252,
            f"n=6 all-21 cleaved cubic G_3 TNT cert (single prime p={p_loc}): rkB=21/21, Terracini=126/126, rkC1={rkC1_6}/6, rk(I_2^2->S_4)={rk4_6}/126, rk(I^2_5)=252/252 => dimT=76",
        )

    for n, k, r_test in [(7, 2, 3), (7, 2, 7), (7, 2, 8), (8, 2, 8), (4, 3, 4), (5, 3, 5)]:
        j = 2 * k
        mk = mons(n, k)
        M = len(mk)
        dc = d_comp(n, j)
        L = dim_L_comp(n, j)
        rng = np.random.default_rng(500 + 10 * n + k)
        ws = [tuple(int(x) for x in rng.integers(1, 100, size=n)) for _ in range(M)]
        B = np.array([ell_pow_vec(mk, w) for w in ws], dtype=np.int64).T
        Binv = inv_mod(B)
        num_eq = r_test * (r_test - 1) // 2
        Jac = np.zeros((num_eq, r_test * n), dtype=np.int64)
        dW = np.zeros((r_test, n, M), dtype=np.int64)
        for a in range(r_test):
            for i in range(n):
                dW[a, i] = ell_pow_deriv_vec(mk, ws[a], i)
        eq_i = 0
        for a in range(r_test):
            for b in range(a + 1, r_test):
                for i in range(n):
                    Jac[eq_i, a * n + i] = int(dW[a, i] @ Binv[b]) % P
                    Jac[eq_i, b * n + i] = int(dW[b, i] @ Binv[a]) % P
                eq_i += 1
        rkJ = rref_rank(Jac)
        mkm1 = mons(n, k - 1)
        B_rem = np.array([ell_pow_vec(mkm1, w) for w in ws[r_test:]], dtype=np.int64).T
        rk_rem = rref_rank(B_rem)
        dim_Cr = L + r_test * n - num_eq
        check(
            rkJ == num_eq and rk_rem == len(mkm1),
            f"IFT Cleaving Cert (n={n}, j={j}, r={r_test}): rkJac={rkJ}/{num_eq}, rk_rem={rk_rem}/{len(mkm1)}, dim C^(r)={dim_Cr} (vs n*d={n*dc})",
        )
        if n == 7 and j == 4 and r_test == 7:
            check(dim_Cr == 321 and dim_Cr > 7 * 44, f"n=7 quartic barrier broken: dim C^(7)_{{7,4}} = {dim_Cr} > 308 = 7*44!")


# ==============================================================================
# BLOCK 4: Theorem D (Exact Boundary of Oszer's Connected-Sum Criterion)
# ==============================================================================
def verify_block_4():
    print("\n=== BLOCK 4: Theorem D (Connected-Sum Positive Tangent Space Boundary) ===")
    for n in [5, 6]:
        p_loc = P32
        rng = np.random.default_rng(777 + n)
        m2, m3, m4, m5, m6, m7 = [mons(n, d) for d in range(2, 8)]
        idx2 = {m: i for i, m in enumerate(m2)}
        idx4 = {m: i for i, m in enumerate(m4)}
        idx5 = {m: i for i, m in enumerate(m5)}
        idx6 = {m: i for i, m in enumerate(m6)}
        idx7 = {m: i for i, m in enumerate(m7)}
        F = rng.integers(1, p_loc, size=len(m5), dtype=np.int64)
        S2F = np.array([[F[idx5[tuple(x + y for x, y in zip(a, b))]] for b in m3] for a in m2], dtype=np.int64)
        R1_S2F = []
        for kv in range(n):
            mat = np.zeros((len(m2), len(m4)), dtype=np.int64)
            for j3, b in enumerate(m3):
                nb = list(b)
                nb[kv] += 1
                mat[:, idx4[tuple(nb)]] = (S2F[:, j3] * (b[kv] + 1)) % p_loc
            R1_S2F.append(mat)
        dim_T1p1 = len(m4) - rref_rank(np.vstack(R1_S2F), p=p_loc)
        _, I3 = rref_null(S2F, p=p_loc)
        nI3 = I3.shape[0]
        rows_S1I3 = []
        for r_i in range(nI3):
            nz = np.nonzero(I3[r_i])[0]
            for kv in range(n):
                row = np.zeros(len(m4), dtype=np.int32)
                for ia in nz:
                    nm = list(m3[ia])
                    nm[kv] += 1
                    row[idx4[tuple(nm)]] = int(I3[r_i, ia])
                rows_S1I3.append(row)
        M_S1I3 = np.array(rows_S1I3, dtype=np.int32)
        rk_I4 = rref_rank(M_S1I3, p=p_loc)
        rows_S2I3 = []
        for r_i in range(nI3):
            nz = np.nonzero(I3[r_i])[0]
            for mm2 in m2:
                row = np.zeros(len(m5), dtype=np.int32)
                for ia in nz:
                    s = tuple(x + y for x, y in zip(m3[ia], mm2))
                    row[idx5[s]] = int(I3[r_i, ia])
                rows_S2I3.append(row)
        rk_I5 = rref_rank(np.array(rows_S2I3, dtype=np.int32), p=p_loc)
        I3sq = []
        for a in range(nI3):
            nza = np.nonzero(I3[a])[0]
            for b in range(a, nI3):
                nzb = np.nonzero(I3[b])[0]
                row = np.zeros(len(m6), dtype=np.int32)
                for ia in nza:
                    ma = m3[ia]
                    ca = int(I3[a, ia])
                    for ib in nzb:
                        s = tuple(x + y for x, y in zip(ma, m3[ib]))
                        row[idx6[s]] = (row[idx6[s]] + ca * int(I3[b, ib])) % p_loc
                I3sq.append(row)
        pcols6, piv6 = fast_echelon32(np.array(I3sq, dtype=np.int32), p=p_loc)
        hom_m1 = len(m6) - len(pcols6)
        rows_7 = []
        for r_i in range(piv6.shape[0]):
            nz = np.nonzero(piv6[r_i])[0]
            for kv in range(n):
                row = np.zeros(len(m7), dtype=np.int32)
                for ia in nz:
                    nm = list(m6[ia])
                    nm[kv] += 1
                    row[idx7[tuple(nm)]] = piv6[r_i, ia]
                rows_7.append(row)
        rk_7 = rref_rank(np.array(rows_7, dtype=np.int32), p=p_loc)
        _, Syz4 = rref_null(M_S1I3.T.astype(np.int64), p=p_loc)
        beta24 = Syz4.shape[0]
        Syz4_3d = Syz4.reshape(beta24, nI3, n)
        rows_S1Syz4 = []
        for s_i in range(beta24):
            for kv in range(n):
                row = np.zeros(nI3 * len(m2), dtype=np.int32)
                for r_i in range(nI3):
                    for l_v in range(n):
                        val = int(Syz4_3d[s_i, r_i, l_v])
                        if val:
                            mm = [0] * n
                            mm[kv] += 1
                            mm[l_v] += 1
                            col = r_i * len(m2) + idx2[tuple(mm)]
                            row[col] = (row[col] + val) % p_loc
                rows_S1Syz4.append(row)
        dim_S1Syz4 = rref_rank(np.array(rows_S1Syz4, dtype=np.int32), p=p_loc)
        beta25 = (len(m2) * nI3 - rk_I5) - dim_S1Syz4
        check(
            dim_T1p1 == 0
            and hom_m1 == n
            and rk_7 == len(m7)
            and rk_I4 == len(m4) - n
            and rk_I5 == len(m5) - 1
            and beta25 == 0,
            f"General quintic X_{n} in A^{n} (full Oszer Thm 7.1 cert): T^1_+1={dim_T1p1}, Hom_-1={hom_m1}, (I^2)_7={rk_7}/{len(m7)}, I=<I_3> (I4={rk_I4}, I5={rk_I5}), beta25={beta25}",
        )

    def compute_conn_sum_T1_pos(n1, n2, j, F_x, G_y):
        N = n1 + n2
        ms = [mons(N, d) for d in range(j + 1)]
        idxs = [{m: i for i, m in enumerate(ms[d])} for d in range(j + 1)]
        Ftot = np.zeros(len(ms[j]), dtype=np.int64)
        for m, c in F_x.items():
            Ftot[idxs[j][m + (0,) * n2]] = (Ftot[idxs[j][m + (0,) * n2]] + c) % P
        for m, c in G_y.items():
            Ftot[idxs[j][(0,) * n1 + m]] = (Ftot[idxs[j][(0,) * n1 + m]] + c) % P
        I_l = {}
        Ip_l = {}
        for m in range(1, j):
            C = np.array([[Ftot[idxs[j][tuple(x + y for x, y in zip(a, b))]] for a in ms[m]] for b in ms[j - m]], dtype=np.int64)
            _, Null = rref_null(C)
            I_l[m] = Null
            Ip_l[m] = C
        out = {}
        for k_deg in range(1, j - 1):
            m = j - k_deg
            rows = []
            for a in range(2, m - 1):
                b = m - a
                if a > b or a not in I_l or b not in I_l:
                    continue
                Ia, Ib = I_l[a], I_l[b]
                for ra in range(Ia.shape[0]):
                    nza = np.nonzero(Ia[ra])[0]
                    for rb in range(Ib.shape[0]):
                        nzb = np.nonzero(Ib[rb])[0]
                        row = np.zeros(len(ms[m]), dtype=np.int64)
                        for ia in nza:
                            ma = ms[a][ia]
                            ca = int(Ia[ra, ia])
                            for ib in nzb:
                                s = tuple(x + y for x, y in zip(ma, ms[b][ib]))
                                row[idxs[m][s]] = (row[idxs[m][s]] + ca * int(Ib[rb, ib])) % P
                        rows.append(row)
            rk_I2 = rref_rank(np.array(rows, dtype=np.int64)) if rows else 0
            dim_I2p = len(ms[m]) - rk_I2
            Ip_prev = Ip_l[m - 1]
            R1_Ip = []
            for kv in range(N):
                mat = np.zeros((Ip_prev.shape[0], len(ms[m])), dtype=np.int64)
                for jb, mb in enumerate(ms[m - 1]):
                    nb = list(mb)
                    nb[kv] += 1
                    mat[:, idxs[m][tuple(nb)]] = (Ip_prev[:, jb] * (mb[kv] + 1)) % P
                R1_Ip.append(mat)
            rk_R1 = rref_rank(np.vstack(R1_Ip))
            out[k_deg] = dim_I2p - rk_R1
        return out

    def compute_single_T1_pos(n, j, F_x):
        ms = [mons(n, d) for d in range(j + 1)]
        idxs = [{m: i for i, m in enumerate(ms[d])} for d in range(j + 1)]
        Ftot = np.zeros(len(ms[j]), dtype=np.int64)
        for m, c in F_x.items():
            Ftot[idxs[j][m]] = c % P
        I_l, Ip_l = {}, {}
        for m in range(1, j):
            C = np.array([[Ftot[idxs[j][tuple(x + y for x, y in zip(a, b))]] for a in ms[m]] for b in ms[j - m]], dtype=np.int64)
            _, Null = rref_null(C)
            I_l[m] = Null
            Ip_l[m] = C
        out = {}
        for k_deg in range(1, j - 1):
            m = j - k_deg
            rows = []
            for a in range(2, m - 1):
                b = m - a
                if a > b or a not in I_l or b not in I_l:
                    continue
                Ia, Ib = I_l[a], I_l[b]
                for ra in range(Ia.shape[0]):
                    nza = np.nonzero(Ia[ra])[0]
                    for rb in range(Ib.shape[0]):
                        nzb = np.nonzero(Ib[rb])[0]
                        row = np.zeros(len(ms[m]), dtype=np.int64)
                        for ia in nza:
                            ma = ms[a][ia]
                            ca = int(Ia[ra, ia])
                            for ib in nzb:
                                s = tuple(x + y for x, y in zip(ma, ms[b][ib]))
                                row[idxs[m][s]] = (row[idxs[m][s]] + ca * int(Ib[rb, ib])) % P
                        rows.append(row)
            rk_I2 = rref_rank(np.array(rows, dtype=np.int64)) if rows else 0
            dim_I2p = len(ms[m]) - rk_I2
            Ip_prev = Ip_l[m - 1]
            R1_Ip = []
            for kv in range(n):
                mat = np.zeros((Ip_prev.shape[0], len(ms[m])), dtype=np.int64)
                for jb, mb in enumerate(ms[m - 1]):
                    nb = list(mb)
                    nb[kv] += 1
                    mat[:, idxs[m][tuple(nb)]] = (Ip_prev[:, jb] * (mb[kv] + 1)) % P
                R1_Ip.append(mat)
            out[k_deg] = dim_I2p - rref_rank(np.vstack(R1_Ip))
        return out

    rng = np.random.default_rng(909)
    Fx3 = {m: int(rng.integers(1, P)) for m in mons(3, 3)}
    Gy3 = {m: int(rng.integers(1, P)) for m in mons(3, 3)}
    t3 = compute_conn_sum_T1_pos(3, 3, 3, Fx3, Gy3)
    check(all(v == 0 for v in t3.values()), f"Connected sum j=3 (3+3): T^1_pos = {t3} (all 0)")

    Fx4 = {m: int(rng.integers(1, P)) for m in mons(3, 4)}
    Gy4 = {m: int(rng.integers(1, P)) for m in mons(3, 4)}
    t4 = compute_conn_sum_T1_pos(3, 3, 4, Fx4, Gy4)
    check(all(v == 0 for v in t4.values()), f"Connected sum j=4 compressed (3+3): T^1_pos = {t4} (all 0)")

    Fx4_nc = {m: (0 if m[0] >= 2 else int(rng.integers(1, P))) for m in mons(3, 4)}
    tx4_nc = compute_single_T1_pos(3, 4, Fx4_nc)
    t4_nc = compute_conn_sum_T1_pos(3, 3, 4, Fx4_nc, Gy4)
    check(
        tx4_nc[1] == 1 and t4_nc[1] == 4 and t4_nc[2] == 0,
        f"Connected sum j=4 non-compressed (x_1^2 in I_X,2): T^1_X={tx4_nc}, T^1_{{X#Y}}={t4_nc} (1 + 0 + 1*3 == 4)",
    )

    m2_3, m4_3 = mons(3, 2), mons(3, 4)
    idx4_3 = {m: i for i, m in enumerate(m4_3)}
    harm_eqs = np.zeros((len(m2_3), len(m4_3)), dtype=np.int64)
    for row_i, mb in enumerate(m2_3):
        for kv in range(3):
            nm = list(mb)
            nm[kv] += 2
            harm_eqs[row_i, idx4_3[tuple(nm)]] = 1
    _, harm_Null = rref_null(harm_eqs)
    Fx4_hvec = (rng.integers(1, P, size=harm_Null.shape[0], dtype=np.int64) @ harm_Null) % P
    Fx4_harm = {m4_3[i]: int(Fx4_hvec[i]) for i in range(len(m4_3))}
    tx4_harm = compute_single_T1_pos(3, 4, Fx4_harm)
    t4_harm = compute_conn_sum_T1_pos(3, 3, 4, Fx4_harm, Gy4)
    check(
        tx4_harm[1] == 0 and t4_harm[1] == 3 and t4_harm[2] == 0,
        f"Connected sum j=4 harmonic ((x1^2+x2^2+x3^2) in I_X,2): T^1_X={tx4_harm} (0!), YET T^1_{{X#Y}}={t4_harm} (0 + 0 + 1*3 == 3!)",
    )

    for nn, j_deg, exp_t1 in [(2, 5, 4), (3, 5, 24), (2, 6, 8)]:
        Fx = {m: int(rng.integers(1, P)) for m in mons(nn, j_deg)}
        Gy = {m: int(rng.integers(1, P)) for m in mons(nn, j_deg)}
        tx = compute_single_T1_pos(nn, j_deg, Fx)
        ty = compute_single_T1_pos(nn, j_deg, Gy)
        t_sum = compute_conn_sum_T1_pos(nn, nn, j_deg, Fx, Gy)
        check(
            all(v == 0 for v in tx.values())
            and all(v == 0 for v in ty.values())
            and t_sum[1] == exp_t1
            and all(t_sum[k_d] == 0 for k_d in range(2, j_deg - 1)),
            f"Connected sum j={j_deg} compressed ({nn}+{nn}): T^1_X=T^1_Y=0, YET T^1_{{X#Y}}={t_sum} (T^1_+1 == {exp_t1}!)",
        )


if __name__ == "__main__":
    t_start = time.time()
    verify_block_1()
    verify_block_2()
    verify_block_3()
    verify_block_4()
    elapsed = time.time() - t_start
    print(f"\nALL {PASSED}/{PASSED} EXACT ASSERTIONS PASSED in {elapsed:.2f}s!")
