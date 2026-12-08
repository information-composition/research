import Release007.HarmonicGluingGerm
/-! # Uniform compact stability of the actual ε-perturbed gap away from vertex zeros
The exponent order may run on any compact parametrization (closed central simplex
with its vertex collars removed; apex×closed normalized face×bounded interval;
or any finite union). Continuity is needed only ON that compact set. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable GluingStability
variable {I X Y G J:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable [TopologicalSpace J] {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)

theorem formal_param_cont (L:ℝ) (M:Fin H.count→(I→ℝ)→ℝ) (z:RareAtlas.Z (V:=V)) (α:J→I→ℝ) (j:J)
    (hα:ContinuousAt α j) (hM:∀c,ContinuousAt (fun j=>M c (α j)) j):
    ContinuousAt (fun u:ℝ×J=>R.formal L u.1 M z (α u.2)) (0,j):=by
  have αC:ContinuousAt (fun u:ℝ×J=>α u.2) (0,j):=hα.comp continuousAt_snd
  have reserveLog (i:I)(c:Fin H.count):ContinuousAt (fun u:ℝ×J=>Real.log (R.reserve L u.1 i c)) (0,j):=by
    have rc:ContinuousAt (fun u:ℝ×J=>R.reserve L u.1 i c) (0,j):=(R.reserve_continuous L i c).continuousAt.comp continuousAt_fst
    apply rc.log
    change R.reserve L 0 i c≠0
    rw [R.reserve_at_zero];exact (traceTable_pos H i c).ne'
  have coeff (i:I):ContinuousAt (fun u:ℝ×J=>α u.2 i) (0,j):=(continuous_apply i).continuousAt.comp αC
  have geom (c:Fin H.count):ContinuousAt (fun u:ℝ×J=>Real.exp (score (α u.2) (R.reserve L u.1) c)) (0,j):=by
    apply Real.continuous_exp.continuousAt.comp; apply tendsto_finset_sum;intro i _;exact (coeff i).mul (reserveLog i c)
  have base(c:Fin H.count):Continuous (fun α=>Real.exp (score α (traceTable H) c)):=by unfold score;fun_prop
  have rat(c:Fin H.count):ContinuousAt (fun u:ℝ×J=>idealRatio (traceTable H) M c (α u.2)) (0,j):=by
    exact ((hM c).comp continuousAt_snd).div ((base c).continuousAt.comp αC) (Real.exp_ne_zero _)
  unfold formal
  apply ContinuousAt.add
  · apply tendsto_finset_sum;intro c _
    exact (((gradeMoment_smooth p a _).continuous.continuousAt.comp αC).sub
      ((gradeMoment_smooth q b _).continuous.continuousAt.comp αC)).mul ((geom c).mul (rat c))
  · exact continuousAt_fst.mul ((R.gap_smooth L z).continuous.continuousAt.comp αC)

theorem compact_formal_stable [CompactSpace J] (L:ℝ) (M:Fin H.count→(I→ℝ)→ℝ) (z:RareAtlas.Z (V:=V)) (α:J→I→ℝ)
    (hα:Continuous α) (hM:∀c,Continuous (fun j=>M c (α j))) (sgn:ℝ)
    (hgap:∀j,0<sgn*R.formal L 0 M z (α j)):
    ∃η:ℝ,0<η ∧ ∀ᶠ ε:ℝ in 𝓝 0,∀j,η<sgn*R.formal L ε M z (α j):=by
  classical
  let f:J→ℝ:=fun j=>sgn*R.formal L 0 M z (α j)
  have fc:Continuous f:=by
    simp only [f,R.formal_zero]
    apply Continuous.mul continuous_const
    apply continuous_finset_sum;intro c _
    exact (((gradeMoment_smooth p a _).continuous.comp hα).sub ((gradeMoment_smooth q b _).continuous.comp hα)).mul (hM c)
  by_cases nj:Nonempty J
  · letI:Nonempty J:=nj
    obtain ⟨j₀,_,hm⟩:=isCompact_univ.exists_isMinOn univ_nonempty fc.continuousOn
    let η:=f j₀/2
    have ep:0<η:=half_pos (hgap j₀)
    have hlow(j:J):η<f j:=lt_of_lt_of_le (half_lt_self (hgap j₀)) (hm (mem_univ j))
    let F (u:ℝ×J):=sgn*R.formal L u.1 M z (α u.2)-η
    have hc(j:J):ContinuousAt F (0,j):=(continuousAt_const.mul (R.formal_param_cont L M z α j hα.continuousAt (fun c=>(hM c).continuousAt))).sub continuousAt_const
    have hF:=compact_positive (univ:Set J) isCompact_univ (0:ℝ) F (fun j _=>hc j) (fun j _=>sub_pos.mpr (hlow j))
    exact ⟨η,ep,hF.mono (fun ε h j=>sub_pos.mp (h j (mem_univ j)))⟩
  · exact ⟨1,zero_lt_one,Eventually.of_forall (fun _ j=>False.elim (nj ⟨j⟩))⟩

/-- Fixed compact parameter set for the unperturbed central/exterior nonvertex inequality. -/
theorem compact_formal_set (K:Set (I→ℝ)) (hK:IsCompact K) (L:ℝ) (M:Fin H.count→(I→ℝ)→ℝ)
    (z:RareAtlas.Z (V:=V)) (hM:∀c,ContinuousOn (M c) K) (sgn:ℝ)
    (h:∀α∈K,0<sgn*R.formal L 0 M z α):
    ∃η:ℝ,0<η ∧ ∀ᶠ ε:ℝ in 𝓝 0,∀α∈K,η<sgn*R.formal L ε M z α:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  obtain ⟨η,hη,he⟩:=R.compact_formal_stable L M z (fun u:K=>u.val) continuous_subtype_val
    (fun c=>continuousOn_iff_continuous_restrict.mp (hM c)) sgn (fun u=>h u.val u.property)
  exact ⟨η,hη,he.mono (fun ε he α hα=>he ⟨α,hα⟩)⟩

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.compact_formal_set



