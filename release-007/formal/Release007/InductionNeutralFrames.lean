import Release007.InductionNeutralDiagram

/-! Positive finite spectral letters carry concrete isometric frames in the
original flag Hilbert space. They resolve every old flag, satisfy the exact
omitted/anchor scalar relation, and permit nonzero arrows only with the
prescribed shift and same simultaneous component. -/
noncomputable section
namespace Release007.Induction.Neutral
open Matrix Quadratic Oblique
open scoped BigOperators MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
variable {C:Type*} [Fintype C] [DecidableEq C] {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]
  {A B:(c:C)→Operator (D c)}
namespace Family
variable {F:Family A B} {L:F.Cover} {ha:∀c,(A c).PosDef} {hb:∀c,(B c).PosDef}

structure Display (F:Family A B) (L:F.Cover) (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef) where
  size:L.idx→C→ℝ→ℕ
  isoFrame:(b:L.idx)→(c:C)→(x:ℝ)→Matrix (Fin (L.size b c)) (Fin (size b c x)) ℂ
  iso:∀b c x,(isoFrame b c x)ᴴ*isoFrame b c x=1
  project:∀b c x,isoFrame b c x*(isoFrame b c x)ᴴ=(F.spec L ha hb b c).proj x

def display (F:Family A B) (L:F.Cover) (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef) : Display F L ha hb := by
  classical
  have ex (b:L.idx) (c:C) (x:ℝ) := projector_frame ((F.spec L ha hb b c).proj x)
      (F.spec_orthogonal L ha hb b c x) (by simp [(F.spec L ha hb b c).mul])
  choose d U e r using ex
  exact ⟨d,U,e,r⟩

namespace Display
variable (G:Display F L ha hb)
def whole (b:L.idx) (c:C) (x:ℝ) :=L.frame b c*G.isoFrame b c x
theorem whole_iso (b:L.idx) (c:C) (x:ℝ) : (G.whole b c x)ᴴ*G.whole b c x=1 := by
  simp only [whole,conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (L.frame b c)ᴴ (L.frame b c) _,L.iso,Matrix.one_mul,G.iso]

theorem frame_resolve (b:L.idx) (c:C) : (∑ x∈(F.spec L ha hb b c).supp,G.isoFrame b c x*(G.isoFrame b c x)ᴴ)=1 := by
  simp only [G.project,(F.spec L ha hb b c).total]

theorem whole_resolve (c:C) : (∑b,∑x∈(F.spec L ha hb b c).supp,G.whole b c x*(G.whole b c x)ᴴ)=1 := by
  have ex (b:L.idx) : (∑x∈(F.spec L ha hb b c).supp,G.whole b c x*(G.whole b c x)ᴴ)=L.frame b c*(L.frame b c)ᴴ := by
    calc _=L.frame b c*(∑x∈(F.spec L ha hb b c).supp,G.isoFrame b c x*(G.isoFrame b c x)ᴴ)*(L.frame b c)ᴴ := by
           simp only [whole,Matrix.conjTranspose_mul,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
         _=_ := by rw [G.frame_resolve,Matrix.mul_one]
  simpa only [ex] using L.resolve c

theorem small_proj_frame (b:L.idx) (c:C) (x:ℝ) : (F.spec L ha hb b c).proj x*G.isoFrame b c x=G.isoFrame b c x := by
  rw [←G.project,Matrix.mul_assoc,G.iso,Matrix.mul_one]

theorem small_frame_proj (b:L.idx) (c:C) (x:ℝ) : (G.isoFrame b c x)ᴴ*(F.spec L ha hb b c).proj x=(G.isoFrame b c x)ᴴ := by
  rw [←G.project,←Matrix.mul_assoc,G.iso,Matrix.one_mul]

theorem whole_ratio (b:L.idx) (c:C) (x:ℝ) :
    (G.whole b c x)ᴴ*A c*G.whole b c x=(Real.exp x:ℂ) • ((G.whole b c x)ᴴ*B c*G.whole b c x) := by
  let S:=F.spec L ha hb b c
  let U:=G.isoFrame b c x
  let X:=F.block L A b c
  let Y:=F.block L B b c
  have hY := Matrix.nonsing_inv_mul Y ((Matrix.isUnit_iff_isUnit_det _).mp (F.faithful L B hb b c).isUnit)
  have h0 : Uᴴ*S.proj x=Uᴴ:=G.small_frame_proj b c x
  have e : Uᴴ*X=(Real.exp x:ℂ) • (Uᴴ*Y) := by
    calc _= (Uᴴ*S.proj x)*(X*Y⁻¹)*Y := by rw [h0]; simp only [Matrix.mul_assoc,hY,Matrix.mul_one]
         _=Uᴴ*((Real.exp x:ℂ) • S.proj x)*Y := by rw [Matrix.mul_assoc Uᴴ, S.rightEig]
         _=_ := by rw [Matrix.mul_smul,h0,Matrix.smul_mul]
  calc _=Uᴴ*X*U := by simp only [U,X,whole,block,Matrix.conjTranspose_mul,Matrix.mul_assoc]
       _=(Real.exp x:ℂ) • (Uᴴ*Y*U) := by rw [e,Matrix.smul_mul]
       _=_ := by simp only [U,Y,whole,block,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem whole_wrong_component (e:F.Edge) (b d:L.idx) (hn:d≠b) (x y:ℝ) :
    (G.whole d (F.target e) y)ᴴ*F.edge e*G.whole b (F.source e) x=0 := by
  calc _=(G.isoFrame d (F.target e) y)ᴴ*(L.frame d (F.target e))ᴴ*(F.edge e*L.frame b (F.source e))*G.isoFrame b (F.source e) x := by
          simp only [whole,conjTranspose_mul,Matrix.mul_assoc]
       _=0 := by rw [L.reduce]; simp only [Matrix.mul_assoc,←Matrix.mul_assoc (L.frame d (F.target e))ᴴ (L.frame b (F.target e)) _,
         L.orth d b _ hn,Matrix.zero_mul,Matrix.mul_zero]

theorem whole_wrong_grade (e:F.Edge) (b:L.idx) {x y:ℝ} (hn:y≠x+F.shift e) :
    (G.whole b (F.target e) y)ᴴ*F.edge e*G.whole b (F.source e) x=0 := by
  let U:=G.isoFrame b (F.source e) x
  let T:=G.isoFrame b (F.target e) y
  let M:=F.smallEdge L b e
  let S:=F.spec L ha hb b (F.source e)
  let R:=F.spec L ha hb b (F.target e)
  have hU:S.proj x*U=U:=G.small_proj_frame ..
  have hT:Tᴴ*R.proj y=Tᴴ:=G.small_frame_proj ..
  have hh : R.proj y*M*S.proj x=0 := unmatched S R M _ ((F.small_shifts L ha hb b e.1).1 e.2.1 e.2.2.1 e.2.2.2) hn
  calc _=Tᴴ*M*U := by simp only [T,M,U,whole,smallEdge,conjTranspose_mul,Matrix.mul_assoc]
       _=(Tᴴ*R.proj y)*M*(S.proj x*U) := by rw [hT,hU]
       _=Tᴴ*(R.proj y*M*S.proj x)*U := by simp only [Matrix.mul_assoc]
       _=0 := by rw [hh,Matrix.mul_zero,Matrix.zero_mul]

end Display
end Family
end Release007.Induction.Neutral
#print axioms Release007.Induction.Neutral.Family.Display.whole_ratio
#print axioms Release007.Induction.Neutral.Family.Display.whole_resolve
#print axioms Release007.Induction.Neutral.Family.Display.whole_wrong_grade