import Release007.AnalyticHockeyMoment
/-! # All positive orders are monotone for the actual finite block instrument
No all-order sandwiched DPI is assumed: these are the alternative, integrated
hockey-stick moments. Equality forces equality in every binary testing curve. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge Graded
variable {F:Type*} [Fintype F]

theorem admissible_sum (h:F→ℝ→ℝ) (a:∀i,Admissible (h i)) : Admissible (fun x=>∑i,h i x) := by
  choose m hm using fun i=>(a i).bounded
  choose r hr hz using fun i=>(a i).cutoff
  refine ⟨continuous_finset_sum _ (fun i _=>(a i).cont),fun x=>Finset.sum_nonneg (fun i _=>(a i).nonneg x),
    ⟨∑i,m i,fun x hx=>Finset.sum_le_sum (fun i _=>hm i x hx)⟩,1+∑i,r i,?_,?_⟩
  · linarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>(hr i).le)]
  · intro x hx
    apply Finset.sum_eq_zero;intro i _
    exact hz i x (by linarith [Finset.single_le_sum (fun i (_:i∈Finset.univ)=>(hr i).le) (Finset.mem_univ i)])

theorem mellin_sum (h:F→ℝ→ℝ) (a:∀i,Admissible (h i)) {t:ℝ} (ht:0<t) :
    mellin t (fun x=>∑i,h i x)=∑i,mellin t (h i) := by
  unfold mellin
  have e:weight t (fun x=>∑i,h i x)=fun x=>∑i,weight t (h i) x:=by funext;simp [weight,Finset.mul_sum]
  rw [e,integral_finset_sum _ (fun i _=>(a i).weight_int ht),Finset.mul_sum]

variable {S G Z W:Type*} [Fintype Z] [Fintype W]

theorem blocks_dpi (H:Flags S G) (src:Z→Fin H.count) (dst:W→Fin H.count)
    {r:ℕ} (K:HKraus H src dst r) (hk:HTNI H src dst K)
    (A B:(z:Z)→Operator (Fin (H.dim (src z)))) (C D:(w:W)→Operator (Fin (H.dim (dst w))))
    (hA:∀z,(A z).PosDef) (hB:∀z,(B z).PosDef) (hC:∀w,(C w).PosDef) (hD:∀w,(D w).PosDef)
    (mapA:HMaps H src dst K A C) (mapB:HMaps H src dst K B D) {t:ℝ} (ht:0<t) :
    (∑w,moment t (C w) (D w))≤∑z,moment t (A z) (B z) ∧
    ((∑w,moment t (C w) (D w))=∑z,moment t (A z) (B z) →
      ∀s>0,(∑w,curve (C w) (D w) s)=∑z,curve (A z) (B z) s) := by
  let f (z:Z):=curve (A z) (B z)
  let g (w:W):=curve (C w) (D w)
  have af (z:Z):Admissible (f z):=by
    letI : Nonempty (Fin (H.dim (src z))) := ⟨⟨0,H.dim_pos _⟩⟩
    exact curve_admissible (hA z) (hB z)
  have ag (w:W):Admissible (g w):=by
    letI : Nonempty (Fin (H.dim (dst w))) := ⟨⟨0,H.dim_pos _⟩⟩
    exact curve_admissible (hC w) (hD w)
  have le (s:ℝ) (_:0<s) : (∑w,g w s)≤∑z,f z s:=by
    let X (z:Z):=A z-s • B z
    let Y (w:W):=C w-s • D w
    have maps:HMaps H src dst K X Y:=by
      intro w
      simp only [X,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.sum_sub_distrib,
        ←Finset.smul_sum,mapA w,mapB w]
    exact (show (∑w,g w s)=∑w,positiveTrace (pencil_hermitian (hC w).1 (hD w).1 s) from
      Finset.sum_congr rfl (fun w _=>curve_eq (hC w).1 (hD w).1 s)).le.trans <|
      (heterogeneous_hinge_contraction H src dst K hk X Y
        (fun z=>pencil_hermitian (hA z).1 (hB z).1 s) (fun w=>pencil_hermitian (hC w).1 (hD w).1 s) maps).trans
        (Finset.sum_congr rfl (fun z _=>(curve_eq (hA z).1 (hB z).1 s).symm)).le
  change (∑w,mellin t (g w))≤∑z,mellin t (f z) ∧ _
  have eg:=mellin_sum g ag ht
  have ef:=mellin_sum f af ht
  refine ⟨eg.symm.le.trans ((mellin_mono (admissible_sum g ag) (admissible_sum f af) ht le).trans ef.le),?_⟩
  intro eq
  exact mellin_rigidity (admissible_sum g ag) (admissible_sum f af) ht le (eg.trans (eq.trans ef.symm))

theorem curve_zero {I:Type*} [Fintype I] [DecidableEq I] {A B:Mat I} (hA:A.PosDef) (hB:B.PosDef) :
    curve A B 0=A.trace.re:=by
  rw [curve,zero_smul,sub_zero,trace_cfc_real hA.1,hA.1.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum,max_eq_left (hA.eigenvalues_pos _).le]

theorem curve_flip {I:Type*} [Fintype I] [DecidableEq I] {A B:Mat I} (hA:A.PosDef) (hB:B.PosDef) {s:ℝ} (hs:0<s) :
    curve A B s=A.trace.re-s*B.trace.re+s*curve B A (s⁻¹) := by
  let X:=A-s • B
  let hX:=pencil_hermitian hA.1 hB.1 s
  let hY:=pencil_hermitian hB.1 hA.1 s⁻¹
  have eq:s • (B-s⁻¹ • A)= -X := by simp [X,smul_sub,smul_smul,hs.ne']
  have r:positiveTrace hX.neg=s*positiveTrace hY :=
    (positiveTrace_congr hX.neg (IsSelfAdjoint.smul (IsSelfAdjoint.all s) hY) eq.symm).trans (positiveTrace_scale hY hs.le)
  rw [negative_affine hX] at r
  rw [curve_eq hA.1 hB.1,curve_eq hB.1 hA.1]
  change positiveTrace hX=A.trace.re-s*B.trace.re+s*positiveTrace hY
  simp only [Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at r
  linear_combination r

#print axioms blocks_dpi
#print axioms curve_flip
end Release007.Analytic.Hockey