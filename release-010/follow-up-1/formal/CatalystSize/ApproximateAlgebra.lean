import CatalystSize.ApproximateCrossings
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # Polynomial eigenvalues of a cleared input pencil -/

open scoped Matrix
open Polynomial Matrix Finset

noncomputable section
namespace Release010.Approximate

variable {K Z : Type*} [Field K] [Fintype Z] [DecidableEq Z]

/-- A polynomial matrix with degrees at most `d` cannot have a polynomial
eigenvalue of higher degree. In the determinant the identity permutation
would then be the unique term of maximal degree. -/
theorem eigen_polynomial_degree [Nonempty Z] (A : Matrix Z Z K[X]) (P : K[X]) (d : ℕ)
    (hA : ∀ j k, (A j k).natDegree ≤ d) (hDet : (P • (1 : Matrix Z Z K[X]) - A).det = 0) :
    P.natDegree ≤ d := by
  by_contra! hP
  let D := P.natDegree
  let M := P • (1 : Matrix Z Z K[X]) - A
  have hdiag (j : Z) : (M j j).natDegree = D := by
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact natDegree_sub_eq_left_of_natDegree_lt ((hA j j).trans_lt hP)
  have hoff {j k : Z} (h : j ≠ k) : (M j k).natDegree < D := by
    simp [M, Matrix.one_apply, h]
    exact (hA j k).trans_lt hP
  have hall (j k : Z) : (M j k).natDegree ≤ D := by
    rcases eq_or_ne j k with rfl | h
    · exact (hdiag j).le
    · exact (hoff h).le
  let f (σ : Equiv.Perm Z) : K[X] := Equiv.Perm.sign σ • ∏ j, M (σ j) j
  have hsmall (σ : Equiv.Perm Z) (hσ : σ ≠ 1) : (f σ).natDegree < Fintype.card Z * D := by
    have hn : ∃ j, σ j ≠ j := by
      by_contra! hn
      exact hσ (Equiv.ext hn)
    obtain ⟨j, hj⟩ := hn
    have hsum : (∑ k, (M (σ k) k).natDegree) < ∑ _ : Z, D :=
      Finset.sum_lt_sum (fun k _ => hall (σ k) k) ⟨j, Finset.mem_univ j, hoff hj⟩
    have hs : (∏ k, M (σ k) k).natDegree < Fintype.card Z * D := by
      exact (natDegree_prod_le _ _).trans_lt (by simpa using hsum)
    simpa [f, Units.smul_def, zsmul_eq_mul] using
      (natDegree_mul_le (p := (Equiv.Perm.sign σ : ℤ)) (q := ∏ k, M (σ k) k)).trans_lt (by simpa using hs)
  have hbig : (f 1).natDegree = Fintype.card Z * D := by
    simp only [f, Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
    rw [natDegree_prod]
    · simp [hdiag]
    · intro j _
      intro h
      have hj := hdiag j
      rw [h, natDegree_zero] at hj
      dsimp [D] at hj
      omega
  have hcoeff : (f 1).coeff (Fintype.card Z * D) ≠ 0 := by
    rw [← hbig, ← leadingCoeff, leadingCoeff_ne_zero]
    intro h
    rw [h, natDegree_zero] at hbig
    have hn : 0 < Fintype.card Z := Fintype.card_pos
    have hD : 0 < D := by dsimp [D]; omega
    exact (Nat.mul_pos hn hD).ne' hbig.symm
  apply hcoeff
  have hsum : (∑ σ, f σ) = 0 := by simpa only [f, M, Matrix.det_apply] using hDet
  have h := congrArg (fun p : K[X] => p.coeff (Fintype.card Z * D)) hsum
  simp only [finset_sum_coeff, coeff_zero] at h
  rwa [Finset.sum_eq_single (1 : Equiv.Perm Z)
    (fun σ _ hn => coeff_eq_zero_of_natDegree_lt (hsmall σ hn)) (by simp)] at h

/-- Clearing the input denominator turns the scalar response into an eigenvalue
of a polynomial matrix. An eigenvalue in the fraction field of a polynomial ring
is a polynomial by integral closedness. -/
theorem eigen_quotient_polynomial [Nonempty Z] (A : Matrix Z Z K[X]) (E N : K[X])
    (hE : E ≠ 0) (v : Z → K[X]) (hv : v ≠ 0)
    (he : E • (A *ᵥ v) = N • v) (d : ℕ) (hA : ∀ j k, (A j k).natDegree ≤ d) :
    ∃ P : K[X], P.natDegree ≤ d ∧ P * E = N := by
  let L := FractionRing K[X]
  let emb := algebraMap K[X] L
  let B : Matrix Z Z L := A.map emb
  let V : Z → L := fun z => emb (v z)
  let eigenvalue : L := emb N / emb E
  have hE' : emb E ≠ 0 := fun h => hE ((IsFractionRing.injective K[X] L) (h.trans (map_zero emb).symm))
  have hV : V ≠ 0 := by
    intro h
    apply hv
    funext z
    apply IsFractionRing.injective K[X] L
    change V z = emb 0
    rw [h, map_zero]
    rfl
  have hmul : B *ᵥ V = eigenvalue • V := by
    ext i
    have h := congrArg (fun a => emb (a i)) he
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Matrix.mulVec, dotProduct, map_sum] at h
    change (B *ᵥ V) i = emb N / emb E * V i
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hE').mpr
    simpa only [B, V, Matrix.mulVec, dotProduct, Matrix.map_apply,
      mul_comm (emb E)] using h
  have hdet : (eigenvalue • (1 : Matrix Z Z L) - B).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨V, hV, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_self]⟩
  have hint : IsIntegral K[X] eigenvalue := by
    refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
    rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    have hs : (scalar Z) eigenvalue = eigenvalue • (1 : Matrix Z Z L) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply, h]
    rw [hs]
    exact hdet
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  have hdet' : (P • (1 : Matrix Z Z K[X]) - A).det = 0 := by
    apply IsFractionRing.injective K[X] L
    rw [RingHom.map_det, map_zero]
    change ((P • (1 : Matrix Z Z K[X]) - A).map emb).det = 0
    change emb P = eigenvalue at hP
    have heq : (P • (1 : Matrix Z Z K[X]) - A).map emb =
        eigenvalue • (1 : Matrix Z Z L) - B := by
      ext i j
      by_cases hij : i = j <;> simp [B, hP, Matrix.one_apply, hij]
    rw [heq]
    exact hdet
  refine ⟨P, eigen_polynomial_degree A P d hA hdet', ?_⟩
  apply IsFractionRing.injective K[X] L
  change emb (P * E) = emb N
  change emb P = eigenvalue at hP
  rw [map_mul, hP]
  exact div_mul_cancel₀ _ hE'

#print axioms eigen_quotient_polynomial

end Release010.Approximate
