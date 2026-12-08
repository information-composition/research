import Release007.AnalyticHockeySimplex
import Release007.AnalyticHockeyRigidity
/-! # Integrated testing profile on CLOSED exponent cones, including every face. -/
noncomputable section
set_option maxHeartbeats 950000
open Matrix Set Filter MeasureTheory
open scoped BigOperators Topology unitInterval ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic
theorem dirLaw_charges_active {X:Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (mix:X→C(unitInterval×X,X)) (h0:∀a y,mix a (0,y)=y) (h1:∀a y,mix a (1,y)=a)
    (n:ℕ) (p:Fin (n+1)→ℝ) (hp:∀i,0≤p i) (v:Fin (n+1)→X) (i:Fin (n+1)) (hi:0<p i) :
    ChargesAt (dirLaw mix n p v:Measure X) (v i) := by
  induction n with
  | zero => have e:i=0:=Fin.ext (by omega);rw [e];exact point_charges _
  | succ n ih =>
    let q:=∑j:Fin (n+1),p j.succ
    have tail (j:Fin (n+1)) (hj:0<p j.succ):=
      ih (fun k=>p k.succ) (fun k=>hp k.succ) (fun k=>v k.succ) j hj
    revert hi
    refine Fin.cases ?_ (fun j=>?_) i
    · intro h
      by_cases e:q=0
      · rw [dirLaw_omit_tail mix h1 n p h e v];exact point_charges _
      · have hq:0<q:=lt_of_le_of_ne (Finset.sum_nonneg fun j _=>hp j.succ) (Ne.symm e)
        obtain ⟨j,hj⟩:∃j:Fin (n+1),0<p j.succ:=by
          by_contra! hn
          exact hq.not_ge (Finset.sum_nonpos fun j _=>hn j)
        rw [dirLaw]
        simpa only [h1] using mixLaw_charges (mix (v 0)) (probBeta (p 0) q)
          (dirLaw mix n (fun j=>p j.succ) (fun j=>v j.succ)) (x:=1) (y:=v j.succ) (beta_charges h hq 1) (tail j hj)
    · intro h
      by_cases e:p 0=0
      · rw [dirLaw_omit_head mix h0 n p e v];exact tail j h
      · have hq:0<q:=h.trans_le (Finset.single_le_sum (f:=fun j:Fin (n+1)=>p j.succ) (fun l _=>hp l.succ) (Finset.mem_univ j))
        rw [dirLaw]
        simpa only [h0] using mixLaw_charges (mix (v 0)) (probBeta (p 0) q)
          (dirLaw mix n (fun j=>p j.succ) (fun j=>v j.succ)) (x:=0) (y:=v j.succ)
            (beta_charges (lt_of_le_of_ne (hp 0) (Ne.symm e)) hq 0) (tail j h)

namespace Hockey
open QuantumHinge
attribute [local irreducible] moment curve mellin profile
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem simplexLaw_active (n:ℕ) (p:Fin (n+1)→ℝ) (hp:∀i,0≤p i) (i:Fin (n+1)) (hi:0<p i) :
    ChargesAt (simplexLaw n p:Measure (Simplex n)) (vert n i) := by
  let C:Convex ℝ (stdSimplex ℝ (Fin (n+1))):=convex_stdSimplex ℝ (Fin (n+1))
  let M:=affineMix (E:=Fin (n+1)→ℝ) (S:=stdSimplex ℝ (Fin (n+1))) C
  have h0 (a y:Simplex n):M a (0,y)=y:=affineMix_zero C a y
  have h1 (a y:Simplex n):M a (1,y)=a:=affineMix_one C a y
  unfold simplexLaw
  exact dirLaw_charges_active M h0 h1 n p hp (vert n) i hi

def closedProfile (A:Mat ι) (n:ℕ) (B:Fin (n+1)→Mat ι) (t:ℝ) (u:Fin (n+1)→ℝ) :=
  ∫x:Simplex n,moment t A (mixLinear B x.1) ∂(simplexLaw n (fun i=>t*u i):Measure (Simplex n))

theorem closedProfile_interior [Nonempty ι] (n:ℕ) {A:Mat ι} (ha:A.PosDef) (B:Fin (n+1)→Mat ι)
    (hb:∀i,(B i).PosDef) {t:ℝ} (ht:0<t) (u:Fin (n+1)→ℝ) (hu:∀i,0<u i) :
    closedProfile A n B t u=profile A n B t u:=(profile_eq_law n ha B hb ht u hu).symm

theorem closed_coll {S G Z:Type*} [Fintype Z] (H:Graded.Flags S G) (src:Z→Fin H.count) (n:ℕ) {t:ℝ} (ht:0<t)
    (A:(z:Z)→Operator (Fin (H.dim (src z)))) (B:Fin (n+1)→(z:Z)→Operator (Fin (H.dim (src z))))
    (ha:∀z,(A z).PosDef) (hb:∀i z,(B i z).PosDef) (u:Fin (n+1)→ℝ) :
    (∑z,closedProfile (A z) n (fun i=>B i z) t u)=
      ∫x,coll H src n ht A B ha hb x ∂(simplexLaw n (fun i=>t*u i):Measure (Simplex n)):=by
  letI (z:Z):Nonempty (Fin (H.dim (src z))):=⟨⟨0,H.dim_pos _⟩⟩
  let F (z:Z):=testMap n (ha z) (fun i=>B i z) (fun i=>hb i z) ht
  let μ:Measure (Simplex n):=simplexLaw n (fun i=>t*u i)
  have e (x:Simplex n):coll H src n ht A B ha hb x=∑z,F z x:=by rw [coll_eval];rfl
  simp only [e]
  change _=∫x,∑z,F z x ∂μ
  rw [integral_finset_sum Finset.univ (f:=fun z x=>F z x) (fun z _=>compact_integrable (F z) μ)]
  rfl

open Graded
variable {S G Z W:Type*} [Fintype Z] [Fintype W]
theorem closed_dpi (H:Flags S G) (src:Z→Fin H.count) (dst:W→Fin H.count)
    {r:ℕ} (K:HKraus H src dst r) (hk:HTNI H src dst K) (n:ℕ)
    (A:(z:Z)→Operator (Fin (H.dim (src z)))) (B:Fin (n+1)→(z:Z)→Operator (Fin (H.dim (src z))))
    (C:(w:W)→Operator (Fin (H.dim (dst w)))) (D:Fin (n+1)→(w:W)→Operator (Fin (H.dim (dst w))))
    (hA:∀z,(A z).PosDef) (hB:∀i z,(B i z).PosDef) (hC:∀w,(C w).PosDef) (hD:∀i w,(D i w).PosDef)
    (mapA:HMaps H src dst K A C) (mapB:∀i,HMaps H src dst K (B i) (D i)) {t:ℝ} (ht:0<t)
    (u:Fin (n+1)→ℝ) (hu:∀i,0≤u i) :
    (∑w,closedProfile (C w) n (fun i=>D i w) t u)≤∑z,closedProfile (A z) n (fun i=>B i z) t u ∧
    ((∃i,0<u i ∧ (∑w,moment t (C w) (D i w))<∑z,moment t (A z) (B i z)) →
      (∑w,closedProfile (C w) n (fun i=>D i w) t u)<∑z,closedProfile (A z) n (fun i=>B i z) t u) := by
  classical
  let P:=coll H src n ht A B hA hB
  let Q:=coll H dst n ht C D hC hD
  let μ:Measure (Simplex n):=simplexLaw n (fun i=>t*u i)
  have le (x:Simplex n):Q x≤P x:=by
    rw [show Q=coll H dst n ht C D hC hD from rfl,coll_eval,show P=coll H src n ht A B hA hB from rfl,coll_eval]
    exact (blocks_dpi H src dst K hk A _ C _ hA (fun z=>mix_pd n (fun i=>hB i z) x)
      hC (fun w=>mix_pd n (fun i=>hD i w) x) mapA (mixture_maps H src dst K n B D mapB x.1) ht).1
  rw [closed_coll H dst n ht C D hC hD u,closed_coll H src n ht A B hA hB u]
  refine ⟨integral_mono (compact_integrable Q μ) (compact_integrable P μ) le,?_⟩
  rintro ⟨i,ui,hi⟩
  have hQ:=coll_eval H dst n ht C D hC hD (vert n i)
  have hP:=coll_eval H src n ht A B hA hB (vert n i)
  simp only [mix_vert] at hQ hP
  exact strict_average_of_vertex (simplexLaw_active n _ (fun j=>mul_nonneg ht.le (hu j)) i (mul_pos ht ui)) P Q le
    (hQ.trans_lt (hi.trans_eq hP.symm))

#print axioms dirLaw_charges_active
#print axioms closed_dpi
end Hockey
end Release007.Analytic