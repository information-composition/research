import Release007.AnalyticRayleigh
import Release007.InductionRelativeSpectral
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! Sylvester's law of positive inertia over complex Hermitian matrices, in
the actual spectral frames used for the hockey-stick integral. The count is
characterized by dimensions of strictly positive compressed subspaces. -/
noncomputable section
namespace Release007.Induction.Frenkel
open Matrix Unitary Analytic.QuantumHinge
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {D J V:Type*} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

structure Frame (A:Operator D) where
  val:D→ℝ
  U:unitary (Operator D)
  dec:A=conjStarAlgAut ℂ (Operator D) U (diagonalPencil val)
def canonical {A:Operator D} (h:A.IsHermitian):Frame A:=⟨h.eigenvalues,h.eigenvectorUnitary,h.spectral_theorem⟩
abbrev PosIdx {D:Type*} (v:D→ℝ):={i:D//0<v i}
def count {D:Type*} [Fintype D] (v:D→ℝ):ℕ:=Fintype.card (PosIdx v)

def incl (f:J→D):Matrix D J ℂ := (1:Operator D).submatrix (Equiv.refl D) f
theorem comp_incl (T:Operator D) (f:J→D):(incl f)ᴴ*T*incl f=T.submatrix f f:=by
  unfold incl;rw [conjTranspose_submatrix,Matrix.conjTranspose_one,one_submatrix_mul,mul_submatrix_one]
  rfl

theorem diag_slice (v:D→ℝ) (f:J→D) (hf:Function.Injective f):
    (diagonalPencil v).submatrix f f=diagonalPencil (v ∘ f) := by
  ext i j
  by_cases e:i=j
  · subst j;simp [diagonalPencil]
  · simp only [diagonalPencil,submatrix_apply,diagonal_apply_ne _ e,diagonal_apply_ne _ (fun h:f i=f j=>e (hf h))]

theorem frame_compress {A:Operator D} (a:Frame A) (f:J→D) (hf:Function.Injective f):
    ((a.U:Operator D)*incl f)ᴴ*A*((a.U:Operator D)*incl f)=diagonalPencil (a.val ∘ f) := by
  conv_lhs => enter [1,2];rw [a.dec]
  rw [conjStarAlgAut_apply,star_eq_conjTranspose]
  have hU:(a.U:Operator D)ᴴ*(a.U:Operator D)=1:=Unitary.coe_star_mul_self _
  simp only [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (a.U:Operator D)ᴴ (a.U:Operator D) _,hU,Matrix.one_mul]
  simpa only [←Matrix.mul_assoc,comp_incl] using diag_slice a.val f hf

theorem pos_frame {A:Operator D} (a:Frame A) (f:J→D) (hf:Function.Injective f) (hv:∀j,0<a.val (f j)):
    ∃K:Matrix D J ℂ,(Kᴴ*A*K).PosDef:= by
  refine ⟨(a.U:Operator D)*incl f,?_⟩
  rw [frame_compress a f hf];apply Matrix.PosDef.diagonal
  exact fun i=>Complex.zero_lt_real.mpr (hv i)

theorem ray_rect (K:Matrix D J ℂ) (A:Operator D) (v:J→ℂ):
    rayValue (Kᴴ*A*K) v=rayValue A (K*ᵥv):=by
  simp only [rayValue,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

theorem dim_compression {A:Operator D} (a:Frame A) (K:Matrix D J ℂ) (h:(Kᴴ*A*K).PosDef):
    Fintype.card J ≤ count a.val := by
  classical
  let L:Matrix (PosIdx a.val) J ℂ:=(((a.U:Operator D)ᴴ*K)).submatrix Subtype.val id
  have inj:L.mulVecLin.ker=⊥:=by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have hp:= (RCLike.pos_iff.1 (h.dotProduct_mulVec_pos hn)).1
    change 0<rayValue (Kᴴ*A*K) x at hp
    rw [ray_rect,a.dec,ray_rotate] at hp
    apply not_le_of_gt hp
    apply Finset.sum_nonpos
    intro i _
    by_cases hv:0<a.val i
    · have hz:=congrFun hx (⟨i,hv⟩:PosIdx a.val)
      change (((a.U:Operator D)ᴴ*K)*ᵥx) i=0 at hz
      change Complex.normSq (((a.U:Operator D)ᴴ*ᵥ(K*ᵥx)) i)*a.val i≤0
      rw [Matrix.mulVec_mulVec,hz];simp
    · exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (le_of_not_gt hv)
  have hh:=LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp inj)
  simpa [count,Module.finrank_pi_fintype] using hh

theorem count_le_compress {A:Operator D} (a:Frame A) {m:ℕ} (h:m≤count a.val) :
    ∃K:Matrix D (Fin m) ℂ,(Kᴴ*A*K).PosDef := by
  classical
  let f:Fin m↪PosIdx a.val:= (Fin.castLEEmb h).trans (Fintype.equivFin (PosIdx a.val)).symm.toEmbedding
  exact pos_frame a (fun k=>(f k).1) (Subtype.val_injective.comp f.injective) (fun k=>(f k).2)

theorem congr_count_le {A:Operator D} {B:Operator J} (a:Frame A) (b:Frame B) (U:Matrix J D ℂ) (h:A=Uᴴ*B*U):
    count a.val≤count b.val := by
  obtain ⟨K,hK⟩:=pos_frame a Subtype.val (Subtype.val_injective (p:=fun k=>0<a.val k)) (fun k=>k.2)
  apply dim_compression b (U*K)
  simpa only [h,Matrix.conjTranspose_mul,Matrix.mul_assoc] using hK

theorem inertia {A:Operator D} {B:Operator J} (a:Frame A) (b:Frame B)
    (U:Matrix J D ℂ) (V:Matrix D J ℂ) (h:A=Uᴴ*B*U) (hh:B=Vᴴ*A*V):
    count a.val=count b.val := le_antisymm (congr_count_le a b U h) (congr_count_le b a V hh)

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.inertia