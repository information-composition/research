import Release007.AnalyticMixedDomain
/-! # Uniform affine-in-order log range of the ONE common blended physical profile -/
noncomputable section
open Set Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Chart
open QuantumHinge Hockey Harmonic
variable {I ι:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype ι] [DecidableEq ι] [Nonempty ι]
def normalized {n:ℕ} (e:Fin (n+1)≃I) (H:I→Mat ι) (δ:ℝ) (x:I→ℝ):=mixed e H δ x/traceCol H x
theorem normalized_vertex {n:ℕ} (e:Fin (n+1)≃I) (H:I→Mat ι) (hp:∀i,(H i).PosDef)
    {δ:ℝ} (hd:0<δ) (a:I):normalized e H δ (Pi.single a 1)=1:=by
  have h (i:I):(Pi.single a 1:I→ℝ) i≤1+δ:=by by_cases hi:i=a <;> simp [hi,Pi.single_apply] <;> linarith
  have trp:0<(H a).trace.re:=(Complex.pos_iff.mp (hp a).trace_pos).1
  have E:logMass H (Pi.single a 1)=Real.log (H a).trace.re:=by
    unfold logMass;rw [Finset.sum_eq_single a] <;> simp_all [Pi.single_apply]
  rw [normalized,mixed_center e H hd _ h,Center.moment,Center.optimizer_at_vertex H hp,traceCol,E,Real.exp_log trp,div_self trp.ne']

theorem out_box (D:ExteriorData I) {t:ℝ} (t0:0≤t) (t2:t≤2) (j:I):out D t j∈Icc (-2:ℝ) 3:=by
  have hw:D.w j≤1:=(Finset.single_le_sum (f:=D.w) (fun j _=>D.nonneg j) (Finset.mem_univ j)).trans_eq D.sum_one
  by_cases e:j=D.apex
  · subst j;rw [out_apex];constructor<;>linarith
  · rw [out_other D t e];constructor<;>nlinarith [mul_nonneg t0 (D.nonneg j),mul_nonneg t0 (sub_nonneg.2 hw)]

theorem mixed_log_bound {n:ℕ} (e:Fin (n+1)≃I) (H:I→Mat ι) (hp:∀i,(H i).PosDef):
    ∃J:ℝ,0<J ∧ ∀δ:ℝ,0<δ→δ≤1→∀B:ℝ,0≤B→∀x∈cutoff I B,
      0<normalized e H δ x ∧ |Real.log (normalized e H δ x)|≤J*(1+B):=by
  obtain ⟨C,hC,cl⟩:=closed_log_envelope H hp
  obtain ⟨K,hK,cb⟩:=center_box H
  obtain ⟨m,M,L,hm,_,_,ml⟩:=closed_mass_envelope H hp
  let J:=C+K
  refine ⟨J,add_pos hC hK,?_⟩
  intro δ hd hδ B hB x hx
  have bk:K≤J*(1+B):=by dsimp [J];nlinarith [mul_nonneg hC.le hB,mul_nonneg hK.le hB]
  have ctr (y:I→ℝ) (hy:∀j,y j∈Icc (-2:ℝ) 3):0<Center.moment H y/traceCol H y ∧ |Real.log (Center.moment H y/traceCol H y)|≤J*(1+B):=
    ⟨div_pos (center_pos H y) (traceCol_pos H y),(cb y hy).trans bk⟩
  rcases hx with hc|⟨D,t,ht,rfl⟩
  · have h1 (j:I):x j≤1:=(Finset.single_le_sum (f:=x) (fun j _=>hc.1 j) (Finset.mem_univ j)).trans_eq hc.2
    rw [normalized,mixed_center e H hd x (fun j=>by linarith [h1 j])]
    exact ctr x (fun j=>⟨by linarith [hc.1 j],by linarith [h1 j]⟩)
  · by_cases Ht:t=0
    · subst t
      have ee:out D 0=Pi.single D.apex 1:=by funext j;simp [out]
      rw [ee,normalized_vertex e H hp hd,Real.log_one,abs_zero]
      exact ⟨one_pos,by linarith⟩
    have tp:0<t:=lt_of_le_of_ne ht.1 (Ne.symm Ht)
    have hw (j):0≤(D.w ∘ e) j:=D.nonneg _
    have hs:(∑j,(D.w ∘ e) j)=1:=(e.sum_comp D.w).trans D.sum_one
    have pM:0<closedProfile (H D.apex) n (H ∘ e) t (D.w ∘ e):=(mul_pos hm (Real.exp_pos _)).trans_le (ml D.apex n e t tp _ hw hs).1
    have eb:C*(1+t)≤J*(1+B):=by dsimp [J];nlinarith [mul_nonneg hC.le (sub_nonneg.2 ht.2),mul_nonneg hK.le hB]
    have ep:0<closedProfile (H D.apex) n (H ∘ e) t (D.w ∘ e)/traceCol H (out D t):=div_pos pM (traceCol_pos _ _)
    have el:|Real.log (closedProfile (H D.apex) n (H ∘ e) t (D.w ∘ e)/traceCol H (out D t))|≤J*(1+B):=by
      rw [traceCol_out e H D t];exact (cl D.apex n e t tp _ hw hs).trans eb
    rw [normalized,mixed_out e H hd D tp]
    by_cases big:2*δ≤t
    · simpa only [gate_one hd big,sub_self,zero_mul,one_mul,zero_add] using And.intro ep el
    · obtain ⟨c0,cb⟩:=ctr (out D t) (out_box D ht.1 (by linarith))
      have gg:=combo_log c0 ep (gate_range δ t).1 (gate_range δ t).2 cb el
      simpa only [add_div,mul_div_assoc] using gg

theorem normalized_contAt {n:ℕ} (e:Fin (n+1)≃I) (H:I→Mat ι) (hp:∀i,(H i).PosDef)
    {δ:ℝ} (hd:0<δ) {x:I→ℝ} (hs:∑i,x i=1):
    ContinuousAt (normalized e H δ) x:=(mixed_contAt e H hp hd hs).div (traceCol_cont H).continuousAt (traceCol_pos H _).ne'

#print axioms normalized_vertex
#print axioms mixed_log_bound
end Release007.Analytic.Chart