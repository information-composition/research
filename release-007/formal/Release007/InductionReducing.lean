import Release007.InductionFaceChannel
import Release007.AnalyticSchur
import Lean.Elab.Tactic.Omega

/-! Finite star-closed lists of arbitrary (not necessarily normal) complex
matrices admit simultaneous irreducible orthogonal blocks. A proper invariant
space gives a genuine second reducing space, the kernel of the adjoint frame.
This supplies the common reducing decomposition for §§3.1 and 7.3 without
postulating finite-C*-algebra structure theory. -/
noncomputable section
namespace Release007.Induction
open Matrix Module Release007.Analytic.Schur
open scoped BigOperators ComplexOrder

variable {D N : Type*} [Fintype D] [DecidableEq D]

def StarClosed (P : N→Operator D) : Prop := ∀n,∃m,P m=(P n)ᴴ

def compress {F : Type*} (U : Matrix D F ℂ) (P : N→Operator D) (n : N) :=
  Uᴴ*P n*U

theorem compress_closed {F : Type*} (U : Matrix D F ℂ) (P : N→Operator D) (hp : StarClosed P) :
    StarClosed (compress U P) := by
  intro n
  obtain ⟨m,hm⟩ := hp n
  exact ⟨m,by simp [compress,hm,Matrix.conjTranspose_mul,Matrix.mul_assoc]⟩

/-- Dimension of an actual isometric frame is the dimension of its subspace. -/
theorem isoFrame_range_finrank {r : ℕ} (U : Matrix D (Fin r) ℂ) (hU : Uᴴ*U=1) :
    finrank ℂ (LinearMap.range U.mulVecLin)=r := by
  rw [LinearMap.finrank_range_of_inj (show Function.Injective U.mulVecLin from isoFrame_injective hU)]
  simp

structure ReducingSplit (P : N→Operator D) where
  l : ℕ
  r : ℕ
  l_pos : 0<l
  r_pos : 0<r
  l_lt : l<Fintype.card D
  r_lt : r<Fintype.card D
  U : Matrix D (Fin l) ℂ
  V : Matrix D (Fin r) ℂ
  U_iso : Uᴴ*U=1
  V_iso : Vᴴ*V=1
  orth : Uᴴ*V=0
  resolve : U*Uᴴ+V*Vᴴ=1
  left_intertwines : ∀n,P n*U=U*compress U P n
  right_intertwines : ∀n,P n*V=V*compress V P n

theorem reducing_split (P : N→Operator D) (hp : StarClosed P) (hir : ¬Analytic.Schur.Irreducible P) :
    Nonempty (ReducingSplit P) := by
  classical
  unfold Analytic.Schur.Irreducible at hir
  push_neg at hir
  obtain ⟨W,hInv,hw0,hwt⟩ := hir
  obtain ⟨l,hl,U,hu,hr⟩ := exists_isoFrame W hw0
  have hu_int (n:N) : P n*U=U*compress U P n := (frame_intertwines U (P n) hu (by rw [hr]; exact hInv n)).symm
  have hl' : l<Fintype.card D := by
    have hh := Submodule.finrank_lt hwt
    rw [←hr,isoFrame_range_finrank U hu] at hh
    simpa using hh
  have hsur : Function.Surjective (Uᴴ).mulVecLin := by
    intro x
    exact ⟨U *ᵥ x,by change Uᴴ *ᵥ (U *ᵥ x)=x; rw [mulVec_mulVec,hu,one_mulVec]⟩
  let Vsp := LinearMap.ker (Uᴴ).mulVecLin
  have hsize : l+finrank ℂ Vsp = Fintype.card D := by
    have hh := LinearMap.finrank_range_add_finrank_ker (Uᴴ).mulVecLin
    have hz : LinearMap.range Uᴴ.mulVecLin=⊤ := LinearMap.range_eq_top.mpr hsur
    rw [hz] at hh
    simpa [Vsp] using hh
  have hv0 : Vsp ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,add_zero] at hsize
    omega
  obtain ⟨r,hrpos,V,hv,hVr⟩ := exists_isoFrame Vsp hv0
  have hr' : r<Fintype.card D := by rw [←hVr,isoFrame_range_finrank V hv] at hsize; omega
  have hort : Uᴴ*V=0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (Uᴴ*V) *ᵥ x = (0:Matrix (Fin l) (Fin r) ℂ) *ᵥ x
    have hh : V *ᵥ x ∈ Vsp := hVr ▸ (show V *ᵥ x∈LinearMap.range V.mulVecLin from ⟨x,rfl⟩)
    change Uᴴ *ᵥ (V *ᵥ x)=0 at hh
    simpa only [←mulVec_mulVec,Matrix.toLin'_apply,Matrix.zero_mulVec] using hh
  have hpt (n:N) : Uᴴ*P n=compress U P n*Uᴴ := by
    obtain ⟨m,hm⟩ := hp n
    have ha := congrArg Matrix.conjTranspose (hu_int m)
    simpa only [compress,hm,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using ha
  have hvInt (n:N) : P n*V=V*compress V P n := by
    apply (frame_intertwines V (P n) hv ?_).symm
    rw [hVr]
    intro z hz
    change Uᴴ *ᵥ z=0 at hz
    change Uᴴ *ᵥ (P n *ᵥ z)=0
    rw [mulVec_mulVec,hpt,←mulVec_mulVec,hz,Matrix.mulVec_zero]
  have he : (V*Vᴴ)*(1-U*Uᴴ)=(1-U*Uᴴ) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change ((V*Vᴴ)*(1-U*Uᴴ)) *ᵥ x = (1-U*Uᴴ) *ᵥ x
    rw [←mulVec_mulVec]
    apply isoFrame_project hv
    rw [hVr]
    change Uᴴ *ᵥ ((1-U*Uᴴ) *ᵥ x)=0
    rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,hu,Matrix.one_mul,sub_self,Matrix.zero_mulVec]
  have horth : Vᴴ*U=0 := by simpa only [Matrix.conjTranspose_zero,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hort
  have hprod : (V*Vᴴ)*(U*Uᴴ)=0 := by
    calc
      _= V*(Vᴴ*U)*Uᴴ := by simp only [Matrix.mul_assoc]
      _=0 := by simp [horth]
  rw [Matrix.mul_sub,Matrix.mul_one,hprod,sub_zero] at he
  exact ⟨⟨l,r,hl,hrpos,hl',hr',U,V,hu,hv,hort,by rw [he]; abel,hu_int,hvInt⟩⟩

end Release007.Induction
#print axioms Release007.Induction.reducing_split