import Release007.AnalyticHockeySector
import Release007.HarmonicExteriorCharts
/-! # All true central vertex jets, including compact families of directions.
The same analytic function is continued a little way across the vertex:
the exterior jet is the negative of the interior jet. -/
noncomputable section
open Set Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Release007.Graded
open Analytic.Center Harmonic
set_option maxHeartbeats 850000
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
def vertexLine (i:I) (v:I→ℝ) (t:ℝ) : I→ℝ :=fun j=>(Pi.single i 1:I→ℝ) j+t*v j
theorem center_vertex (p:Table I X) (hp:Positive p) (a:X→G) (H:Flags I G) (g:G) (i:I):
    trueCenter p a H g (Pi.single i 1)=occMass p a H i g:=by
  rw [←trueCenter_eq p hp a H g,←lifted_mass p a H g i]
  apply Finset.sum_congr rfl;intro z _
  unfold Analytic.Center.moment
  rw [optimizer_at_vertex (fun j=>liftedState p a H g j z) (fun j=>(H.faithful j _).smul (hp j _))]

theorem center_analytic (p:Table I X) (hp:Positive p) (a:X→G) (H:Flags I G) (g:G) (α:I→ℝ):
    AnalyticAt ℝ (trueCenter p a H g) α:=by
  have e:(trueCenter p a H g)=(fun k=>∑z:Occ a H.grade g,Analytic.Center.moment (fun i=>liftedState p a H g i z) k):=
    funext fun k=>(trueCenter_eq p hp a H g k).symm
  rw [e];exact Finset.analyticAt_fun_sum _ (fun z _=>moment_analytic _ _)

theorem center_jet (p:Table I X) (hp:Positive p) (a:X→G) (H:Flags I G) (g:G) (i:I)
    (v:I→ℝ) (hv:∑j,v j=0) :
    HasDerivAt (fun t=>trueCenter p a H g (vertexLine i v t)) (-(∑j,v j*sectorKL p a H i j g)) 0:=by
  have d (z:Occ a H.grade g):=moment_derivative (fun j=>liftedState p a H g j z) (Pi.single i 1) v (by simp) hv
  have d' (z:Occ a H.grade g):HasDerivAt
      (fun t=>Analytic.Center.moment (fun j=>liftedState p a H g j z) (vertexLine i v t))
      (-(∑j,v j*rawKL (liftedState p a H g i z) (liftedState p a H g j z))) 0:=by
    have hz:=d z
    rw [optimizer_at_vertex (fun j=>liftedState p a H g j z) (fun j=>(H.faithful j _).smul (hp j _)) i] at hz
    exact hz
  have A:=HasDerivAt.sum (u:=Finset.univ) (fun z _=>d' z)
  have hfun:(fun t=>trueCenter p a H g (vertexLine i v t))=(fun t=>∑z:Occ a H.grade g,Analytic.Center.moment (fun j=>liftedState p a H g j z) (vertexLine i v t)):=
    funext fun t=>(trueCenter_eq p hp a H g _).symm
  rw [hfun]
  convert A using 1
  · funext l;simp
  · rw [Finset.sum_neg_distrib,Finset.sum_comm]
    simp only [sectorKL,liftedState,Finset.mul_sum]

theorem kl_self_zero (p:Table I X) (a:X→G) (H:Flags I G) (g:G) (i:I):sectorKL p a H i i g=0:=by
  simp [sectorKL,rawKL]

def centeredDir (D:ExteriorData I):I→ℝ:=fun j=>D.w j-(Pi.single D.apex 1:I→ℝ) j
theorem sum_centeredDir (D:ExteriorData I):(∑j,centeredDir D j)=0:=by simp [centeredDir,Finset.sum_sub_distrib,D.sum_one]

theorem center_gap_jet (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (H:Flags I G) (z:G) (D:ExteriorData I):
    HasDerivAt
      (fun t=>trueCenter q b H z (vertexLine D.apex (centeredDir D) t)-trueCenter p a H z (vertexLine D.apex (centeredDir D) t))
      (∑j,D.w j*(sectorKL p a H D.apex j z-sectorKL q b H D.apex j z)) 0:=by
  have h:=(center_jet q hq b H z D.apex (centeredDir D) (sum_centeredDir D)).sub
    (center_jet p hp a H z D.apex (centeredDir D) (sum_centeredDir D))
  have pick (f:I→ℝ):(∑j,(Pi.single D.apex 1:I→ℝ) j*f j)=f D.apex:=by
    rw [Finset.sum_eq_single D.apex] <;> simp_all [Pi.single_apply]
  convert h using 1
  simp only [centeredDir,sub_mul,mul_sub,Finset.sum_sub_distrib,pick,kl_self_zero,sub_zero]
  ring

theorem center_gap_jet_uniform (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G)
    (g:G) (hi:∀i j:I,i≠j→StrictPair p q a b H i j g) :
    ∃κ:ℝ,0<κ ∧ ∀D:ExteriorData I,κ≤∑j,D.w j*(sectorKL p a H D.apex j g-sectorKL q b H D.apex j g):=by
  classical
  let f:I×I→ℝ:=fun x=>if x.1=x.2 then 1 else sectorKL p a H x.1 x.2 g-sectorKL q b H x.1 x.2 g
  have fp (x:I×I):0<f x:=by dsimp [f];split<;>rename_i e
                            ·norm_num
                            ·exact sub_pos.2 (hi _ _ e).1
  cases isEmpty_or_nonempty I with
  | inl he=>letI:=he;exact ⟨1,one_pos,fun D=>isEmptyElim D.apex⟩
  | inr he=>
    letI:=he
    obtain ⟨u,_,min⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    refine ⟨f u,fp _,?_⟩
    intro D
    calc f u = ∑j,D.w j*f u:=by rw [←Finset.sum_mul,D.sum_one,one_mul]
         _ ≤ ∑j,D.w j*f (D.apex,j):=Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (min _ (Finset.mem_univ _)) (D.nonneg _)
         _ = _ :=by
           apply Finset.sum_congr rfl;intro j _
           by_cases e:D.apex=j
           · subst j;simp [D.zero_apex]
           · simp [f,e]

#print axioms center_jet
#print axioms center_gap_jet
#print axioms center_gap_jet_uniform
end Release007.Graded