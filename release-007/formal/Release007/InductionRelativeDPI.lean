import Release007.InductionRelativeSpectral
import Release007.InductionRelativePull

/-! The rectangular data-processing inequality for the authentic finite
spectral resolvent, including the optimizer, not a hypothesis of monotonicity. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix Quadratic
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 750000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

def optCoords (a:Spec A) (b:Spec B) (s:ℝ):Operator D:=Matrix.of (fun i j=>((1/(s+ratio a b i j):ℝ):ℂ)*(a.Uᴴ*b.U) i j)
def opt (a:Spec A) (b:Spec B) (s:ℝ):Operator D:= uncoords a b (optCoords a b s)
def spValue (a:Spec A) (b:Spec B) (s:ℝ):ℝ:=∑j,∑i,weight a b i j/(s+ratio a b i j)

theorem opt_eq (a:Spec A) (b:Spec B) {s:ℝ} (hs:0≤s) :
    A*opt a b s+(s:ℂ) • (opt a b s*B)=B := by
  apply (show Function.LeftInverse (uncoords a b) (coords a b) from uncoords_coords a b).injective
  rw [coords_linear,coords_left,coords_right,coords_second]
  simp only [opt,coords_uncoords]
  ext i j
  simp only [diag,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,optCoords,Matrix.of_apply]
  let p:=a.val i
  let q:=b.val j
  let v:ℝ:=1/(s+ratio a b i j)
  have hq:0<q:=b.pos j
  have hden:0<s+ratio a b i j:=add_pos_of_nonneg_of_pos hs (div_pos (a.pos i) hq)
  have he:p*v+s*(v*q)=q := by
    have hv:v*(s+ratio a b i j)=1 := by dsimp only [v];field_simp [hden.ne']
    have hy:q*(s+ratio a b i j)=q*s+p := by dsimp only [p,q,ratio];field_simp [(b.pos j).ne'] <;> ring
    calc _=(q*(s+ratio a b i j))*v := by rw [hy];ring
         _=q*(v*(s+ratio a b i j)) := by ring
         _=q := by rw [hv,mul_one]
  have he':(p:ℂ)*(v:ℂ)+(s:ℂ)*((v:ℂ)*(q:ℂ))=(q:ℂ):=by exact_mod_cast he
  change (p:ℂ)*((v:ℂ)*_)+(s:ℂ)*(((v:ℂ)*_)*(q:ℂ))=_*(q:ℂ)
  calc _ = ((p:ℂ)*(v:ℂ)+(s:ℂ)*((v:ℂ)*(q:ℂ)))*(a.Uᴴ*b.U) i j := by ring
       _=_:=by rw [he',mul_comm]

theorem ip_opt (a:Spec A) (b:Spec B) (s:ℝ):ip (opt a b s) B=spValue a b s := by
  rw [←pair_coords a b (opt a b s) B,coords_second]
  simp only [opt,coords_uncoords,ip_sum,spValue]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _
  simp only [optCoords,Matrix.of_apply,diag,Matrix.mul_diagonal]
  rw [mul_comm ((a.Uᴴ*b.U) i j) (b.val j:ℂ),elem]
  unfold weight; ring

theorem optimum (a:Spec A) (b:Spec B) (ha:A.PosSemidef) (hb:B.PosSemidef) {s:ℝ} (hs:0≤s) (X:Operator D):
    score A B s X ≤ spValue a b s := (score_upper A B ha hb hs _ (opt_eq a b hs) X).trans_eq (ip_opt a b s)

theorem attained (a:Spec A) (b:Spec B) {s:ℝ} (hs:0≤s):
    score A B s (opt a b s)=spValue a b s := (score_at_solution A B s _ (opt_eq a b hs)).trans (ip_opt a b s)

section Heterogeneous
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V] {M:Z→Type*} {N:W→Type*}
  [∀z,Fintype (M z)] [∀w,Fintype (N w)] [∀z,DecidableEq (M z)] [∀w,DecidableEq (N w)]

theorem spectral_resolvent_dpi (K:KFamily M N V) (ht:tpFamily K) (A B:(z:Z)→Operator (M z))
    (C D:(w:W)→Operator (N w)) (ha:∀z,(A z).PosSemidef) (hb:∀z,(B z).PosSemidef)
    (hA:∀w,mapped K A w=C w) (hB:∀w,mapped K B w=D w)
    (a:(z:Z)→Spec (A z)) (b:(z:Z)→Spec (B z)) (c:(w:W)→Spec (C w)) (d:(w:W)→Spec (D w)) (s:ℝ) (hs:0≤s) :
    (∑w,spValue (c w) (d w) s) ≤ ∑z,spValue (a z) (b z) s := by
  let Y:=fun w=>opt (c w) (d w) s
  have hh:=score_pull K ht A B ha hb s hs Y
  simp only [hA,hB,Y,attained _ _ hs] at hh
  exact le_trans hh <| Finset.sum_le_sum fun z _=>optimum (a z) (b z) (ha z) (hb z) hs _

end Heterogeneous
end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.spectral_resolvent_dpi