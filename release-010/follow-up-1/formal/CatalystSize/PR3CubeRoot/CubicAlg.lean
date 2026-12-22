import CatalystSize.PR3CubeRoot.Mixture

/-! # AG1: the modified operations and the exact interpolation identity

Coordinates `(T, u, v)` of the equal-diagonal disk, `w = u + i v`. For a signed cubic
coefficient `q` and center `t`, the perturbation is `E(z) = q (z - t)^3`. The input-one change
`q M1(t)` (plus) and `-q M1(t) + s M2` (minus) is the solution of (AG3), computed exactly. -/

open scoped Matrix

noncomputable section
namespace Release010.Approximate.PR3H

def sS : ℝ := 1 / 2 ^ 40
def e1 (q t : ℝ) : ℝ := q * (1 - t) ^ 3 / 16
def e2r (q t : ℝ) : ℝ := -q * (19 * t ^ 3 + 15 * t ^ 2 - 75 * t + 25) / 100
def e2i (q t : ℝ) : ℝ := q * (41 * t ^ 3 - 165 * t ^ 2 + 75 * t + 25) / 200
def L0 (t : ℝ) : ℝ := 3 * (1 - t) * (3 * t ^ 2 - 22 * t + 3) / 80

def M1 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-3 * (t - 1) ^ 2 * (5 * t + 3) / 64, (43 * t ^ 3 - 105 * t ^ 2 - 15 * t + 45) / 160,
      -(t ^ 3 + 30 * t ^ 2 - 45 * t + 10) / 40;
     (43 * t ^ 3 - 105 * t ^ 2 - 15 * t + 45) / 160, -3 * (17 * t ^ 3 - 35 * t ^ 2 - 5 * t + 15) / 80,
      (t ^ 3 + 30 * t ^ 2 - 45 * t + 10) / 20;
     (t ^ 3 + 30 * t ^ 2 - 45 * t + 10) / 40, -(t ^ 3 + 30 * t ^ 2 - 45 * t + 10) / 20,
      -(49 * t ^ 3 - 117 * t ^ 2 + 3 * t + 41) / 64]
def M2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, -2, 4; 2, -4, -2]
/-- `R_E` and `R_{I-E}` with reset `σ = (1, 1/2, 0)`. -/
def RE : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 1 / 4, 0; 1 / 4, 1 / 8, 0; 0, 0, 0]
def RIE : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, -1 / 4, 0; 1 / 4, -1 / 8, 0; 0, 0, 0]

def Aop (q t : ℝ) : Fin 2 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![![mulOp (1 / 4 + e1 q t) (3 / 20 + e2r q t) (1 / 5 + e2i q t), RE + q • M1 t, 0],
    ![mulOp (3 / 4 - e1 q t) (3 / 4 - sS - e2r q t) (-e2i q t), RIE - q • M1 t + sS • M2,
      mulOp 1 (3 / 5 - 4 * sS) (4 / 5)]]

/-- `D` times the state `X(z)`. -/
def Yv (z : ℝ) : Fin 3 → ℝ := ![D z, (1 - z) * (5 - 3 * z) / 2, 2 * z * (1 - z)]

def Qy (q t z : ℝ) : Fin 2 → ℝ := ![Qh z + q * (z - t) ^ 3, Sh z - Qh z - q * (z - t) ^ 3]

theorem key_identity (q t z : ℝ) (y : Fin 2) :
    ∑ x, Ph z x • (Aop q t y x *ᵥ Yv z) = Qy q t z y • Yv z := by
  fin_cases y <;> ext i <;> fin_cases i <;>
    simp only [Fin.sum_univ_three, Aop, mulOp, Matrix.mulVec, dotProduct, Ph, Yv, Qy, Qh, Sh, Nf,
      D, M1, M2, RE, RIE, e1, e2r, e2i, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Finset.sum_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.vecHead,
      Matrix.vecTail, Pi.zero_apply, Function.comp_apply, Fin.succ_zero_eq_one] <;> ring

end Release010.Approximate.PR3H
