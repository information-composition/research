import Release007.AnalyticMixedDomain
import Release007.AnalyticHockeyClosedSector
import Release007.AnalyticSectorJets
/-! # The one physical raw flag profile tested by the aggregator.
Exp-scores, trace and strict KL constants are the original unmodified ones. -/
noncomputable section
open Set Matrix
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Graded
open Analytic.Chart Analytic.Hockey Harmonic
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
def sectorProfile (p:Table I X) (a:X→G) (H:Flags I G) (g:G) (α:I→ℝ) (F:Fin H.count→ℝ):=
  ∑z:Occ a H.grade g,Real.exp (∑i,α i*Real.log (p i z.1.1))*F z.1.2
def flagsCenter (H:Flags I G) (x:I→ℝ) (c:Fin H.count):=Analytic.Center.moment (fun j=>H.block j c) x
def flagsExterior {n:ℕ} (e:Fin (n+1)≃I) (H:Flags I G) (D:ExteriorData I) (t:ℝ) (c:Fin H.count):=
  closedProfile (H.block D.apex c) n (fun j=>H.block (e j) c) t (D.w ∘ e)
def flagsMixed {n:ℕ} (e:Fin (n+1)≃I) (H:Flags I G) (δ:ℝ) (x:I→ℝ) (c:Fin H.count):=
  mixed e (fun j=>H.block j c) δ x
theorem exp_out_weight {n:ℕ} (e:Fin (n+1)≃I) (P:I→ℝ) (hp:∀i,0<P i) (D:ExteriorData I) (t:ℝ):
    Real.exp (∑i,out D t i*Real.log (P i))=exteriorWeight P D.apex e t (D.w ∘ e):=by
  have pick:(∑j,(Pi.single D.apex 1:I→ℝ) j*Real.log (P j))=Real.log (P D.apex):=by
    rw [Finset.sum_eq_single D.apex] <;>simp_all [Pi.single_apply]
  simp only [out,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,pick,exteriorWeight,Function.comp_apply]
  simp only [Real.rpow_def_of_pos (hp _),←Real.exp_sum,←Real.exp_add]
  congr 1
  change _=Real.log (P D.apex)*(1+t)+∑j,Real.log (P (e j))*(-(t*D.w (e j)))
  rw [e.sum_comp (fun k=>Real.log (P k)*(-(t*D.w k)))]
  simp only [Finset.mul_sum]
  rw [show (∑k,Real.log (P k)*(-(t*D.w k)))=-(∑k,t*(D.w k*Real.log (P k))) from by
    rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro j _;ring];ring

theorem sector_exterior {n:ℕ} (e:Fin (n+1)≃I) (p:Table I X) (hp:Positive p) (a:X→G) (H:Flags I G)
    (g:G) (D:ExteriorData I) (t:ℝ):
    sectorProfile p a H g (out D t) (flagsExterior e H D t)=closedExterior p a H g D.apex n e t (D.w ∘ e):=by
  unfold sectorProfile closedExterior
  apply Finset.sum_congr rfl;intro z _
  rw [exp_out_weight e (fun i=>p i z.1.1) (fun i=>hp i z.1.1) D t];rfl
theorem sector_exterior_strict {n:ℕ} (e:Fin (n+1)≃I) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (H:Flags I G) (g:G) (Q:quantumSector p q a b H g)
    (sig:AllDeficit p q a b H g ∨ ∀i j:I,i≠j→StrictPair p q a b H i j g) (D:ExteriorData I) {t:ℝ} (ht:0<t):
    sectorProfile q b H g (out D t) (flagsExterior e H D t)<sectorProfile p a H g (out D t) (flagsExterior e H D t):=by
  rw [sector_exterior e q hq,sector_exterior e p hp]
  apply closedExterior_strict p q hp hq a b H g Q D.apex n e ht (D.w ∘ e) (fun i=>D.nonneg _) ((e.sum_comp D.w).trans D.sum_one)
  rcases sig with H|H
  · exact Or.inl (H D.apex)
  · exact Or.inr ⟨e.symm D.anchor,by simpa using D.anchor_pos,by simpa using (H D.apex D.anchor (Ne.symm D.anchor_ne)).1⟩

theorem sector_mixed_out {n:ℕ} (e:Fin (n+1)≃I) (p:Table I X) (a:X→G) (H:Flags I G) (g:G)
    {δ:ℝ} (hd:0<δ) (D:ExteriorData I) {t:ℝ} (ht:0<t):
    sectorProfile p a H g (out D t) (flagsMixed e H δ (out D t)) =
      (1-blendGate δ t)*trueCenter p a H g (out D t)+blendGate δ t*sectorProfile p a H g (out D t) (flagsExterior e H D t):=by
  unfold sectorProfile trueCenter flagsMixed flagsExterior
  simp_rw [mixed_out e _ hd D ht]
  simp only [Finset.mul_sum,mul_add,add_mul,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro z _ <;> ring <;> rfl

theorem out_line (D:ExteriorData I) (t:ℝ):out D t=vertexLine D.apex (centeredDir D) (-t):=by
  funext j; unfold out vertexLine centeredDir;ring

theorem sector_mixed_positive {n:ℕ} (e:Fin (n+1)≃I) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (H:Flags I G) (g:G) (Q:quantumSector p q a b H g)
    (sig:AllDeficit p q a b H g ∨ ∀i j:I,i≠j→StrictPair p q a b H i j g)
    {δ:ℝ} (hd:0<δ) (centerSmall:∀D:ExteriorData I,∀t,0<t→t≤2*δ→trueCenter q b H g (out D t)<trueCenter p a H g (out D t))
    (D:ExteriorData I) {t:ℝ} (ht:0<t):
    sectorProfile q b H g (out D t) (flagsMixed e H δ (out D t))<sectorProfile p a H g (out D t) (flagsMixed e H δ (out D t)):=by
  rw [sector_mixed_out e q b H g hd D ht,sector_mixed_out e p a H g hd D ht]
  have E:=sector_exterior_strict e p q hp hq a b H g Q sig D ht
  by_cases h:2*δ≤t
  · simpa only [gate_one hd h,sub_self,zero_mul,one_mul,zero_add] using E
  have C:=centerSmall D t ht (le_of_not_ge h)
  obtain ⟨lo,up⟩:=gate_range δ t
  by_cases eg:blendGate δ t=1
  · simpa only [eg,sub_self,zero_mul,one_mul,zero_add] using E
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left C (sub_pos.2 (lt_of_le_of_ne up eg))) (mul_le_mul_of_nonneg_left E.le lo)

#print axioms sector_exterior_strict
#print axioms sector_mixed_positive
end Release007.Graded