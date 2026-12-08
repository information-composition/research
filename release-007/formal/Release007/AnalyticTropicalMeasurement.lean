import Release007.AnalyticRayPOVM
/-! # Uniform finite quantum measurement of all exterior tropical rates, §4.3.
There is a single finite measurement for all direction weights, every choice
of apex, and every active set of denominator coordinates (including zeros). -/
noncomputable section
open Set Matrix
open scoped BigOperators Topology ComplexOrder
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem finiteLogRayNet {K : Type*} [Fintype K]
    (H : K→Mat I) (h : ∀i,(H i).PosDef) {ε : ℝ} (he : 0<ε) :
    ∃G : Finset (UnitRay I), ∀v : UnitRay I,∃w∈G,∀i,
      |Real.log (rayValue (H i) v)-Real.log (rayValue (H i) w)|<ε := by
  classical
  let L (v : UnitRay I) (i : K) := Real.log (rayValue (H i) v)
  have hc : Continuous L := continuous_pi fun i=>(ray_cont_vec _).log (fun v=>(ray_pos (h i) v).ne')
  obtain ⟨T,hsub,hfin,hcover⟩:=finite_cover_balls_of_compact (isCompact_range hc) he
  have hpre (t : T) : ∃v,L v=(t:K→ℝ) := hsub t.2
  choose V hV using hpre
  letI : Fintype T := hfin.fintype
  let G := Finset.univ.image V
  refine ⟨G,?_⟩;intro v
  have hit:=hcover (mem_range_self v)
  obtain ⟨u,hu,hr⟩:=mem_iUnion₂.1 hit
  let k : T := ⟨u,hu⟩
  refine ⟨V k,Finset.mem_image.2 ⟨k,Finset.mem_univ _,rfl⟩,?_⟩
  intro i
  have ht : dist (L v) (L (V k))<ε := by rw [hV];exact hr
  exact (dist_le_pi_dist (L v) (L (V k)) i).trans_lt ht

/-- Tropical rate of an actual finite classical table at one measurement
outcome. Scaling every coordinate by the same positive ray weight cancels. -/
def RayPOVM.atomRate {O J : Type*} [Fintype O] [Fintype J] (D : RayPOVM I O)
    (A : Mat I) (B : J→Mat I) (u : J→ℝ) (o : O) :=
  Real.log (D.row A o)-∑i,u i*Real.log (D.row (B i) o)

theorem RayPOVM.atomRate_eq {O J : Type*} [Fintype O] [Fintype J] (D : RayPOVM I O)
    {A : Mat I} (hA : A.PosDef) (B : J→Mat I) (hB : ∀i,(B i).PosDef) {u : J→ℝ}
    (hu : ∑i,u i=1) (o : O) :
    D.atomRate A B u o=rayRate A B u (D.vec o) := by
  unfold RayPOVM.atomRate RayPOVM.row rayRate
  have hh (j : J) : Real.log (D.weight o*rayValue (B j) (D.vec o))=
      Real.log (D.weight o)+Real.log (rayValue (B j) (D.vec o)) :=
    Real.log_mul (D.pos o).ne' (ray_pos (hB j) _).ne'
  simp only [hh,Real.log_mul (D.pos o).ne' (ray_pos hA (D.vec o)).ne',mul_add]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,hu,one_mul];ring

/-- One genuine measurement with strictly positive atoms, exact row masses,
and the entire tropical sandwich at once, for arbitrary finite matrix
dimension and active denominator set. -/
theorem uniform_measurement_tropical {K : Type*} [Fintype K]
    (H : K→Mat I) (h : ∀i,(H i).PosDef) {ε : ℝ} (he : 0<ε) :
    ∃(G : Finset (UnitRay I))(D : RayPOVM I (G⊕I)),
     ∀ (a : K) {J : Type} [Fintype J] (b : J→K) (u : J→ℝ),
      (∀i,0≤u i)→(∑i,u i=1)→
       (∀o,D.atomRate (H a) (H ∘ b) u o≤maxRayRate (H a) (H ∘ b) u) ∧
       ∃o,maxRayRate (H a) (H ∘ b) u-ε≤D.atomRate (H a) (H ∘ b) u o := by
  classical
  obtain ⟨G,hG⟩:=finiteLogRayNet H h (show 0<ε/2 by linarith)
  let D := completeRays (I:=I) (fun k:G=>(k:UnitRay I))
  refine ⟨G,D,?_⟩
  intro a J _ b u hu hsum
  have hB (j:J) : ((H ∘ b) j).PosDef := h _
  obtain ⟨v,hm,hmax⟩:=maxRayRate_attained (h a) (H ∘ b) hB u
  have eq := fun o=>D.atomRate_eq (h a) (H ∘ b) hB hsum o
  refine ⟨fun o=> (eq o).le.trans ((hmax _).trans hm.le),?_⟩
  obtain ⟨w,hw,hle⟩:=hG v
  let o : G⊕I := Sum.inl ⟨w,hw⟩
  have hv : D.vec o=w := rfl
  refine ⟨o,?_⟩
  rw [eq,hv,←hm]
  have hh (j : J) : u j*(Real.log (rayValue (H (b j)) w)-Real.log (rayValue (H (b j)) v))≤u j*(ε/2) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 (hle (b j))).1]) (hu j)
  have hs:=Finset.sum_le_sum (fun j (_ : j∈Finset.univ)=>hh j)
  simp_rw [mul_sub] at hs
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hsum,one_mul] at hs
  unfold rayRate
  dsimp only [Function.comp_apply]
  linarith [(abs_lt.1 (hle a)).2]
#print axioms RayPOVM.atomRate_eq
#print axioms uniform_measurement_tropical
end Release007.Analytic.QuantumHinge