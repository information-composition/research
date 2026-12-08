import Release007.HarmonicPoolAdjoint
import Release007.HarmonicMetricChannel
/-! # The metric-correct Euclidean Kraus maps on actual scaled-intertwining physical branches -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic

theorem dual_of_twisted {D E F G : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    (B : Operator D) (C : Operator E) (hb:B.PosDef) (hc:C.PosDef)
    (X:Matrix D F ℂ) (Y:Matrix E G ℂ) (K:Matrix E D ℂ) (L:Matrix F G ℂ)
    (hd:(root B*Kᴴ*(root C)⁻¹)*Y=X*L)
    (hf:(root B*Kᴴ*(root C)⁻¹)ᴴ*X=Y*Lᴴ) :
    (metricV C Y)ᴴ*K=Lᴴ*(metricV B X)ᴴ ∧ K*metricW B X=metricW C Y*Lᴴ := by
  have hI := root_pd B hb
  have hO := root_pd C hc
  have t := congrArg (fun A : Matrix D G ℂ => (root B)⁻¹*A) hd
  have u : Kᴴ*metricV C Y=metricV B X*L := by
    simpa only [metricV,←Matrix.mul_assoc,left_inv_of_pd _ hI,Matrix.one_mul] using t
  constructor
  · simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose u
  · have t' := congrArg (fun A : Matrix E F ℂ => root C*A) hf
    simpa only [metricW,Matrix.conjTranspose_mul,hO.inv.isHermitian.eq,hI.isHermitian.eq,
      Matrix.conjTranspose_conjTranspose,←Matrix.mul_assoc,right_inv_of_pd _ hO,Matrix.one_mul] using t'

/-- Family of actual Eq.(24) isometric and row-channel identities, including
every spectator row. Its inputs are only the original positive states, actual
rectangular branch and the physical relative tie, not a prescribed block form
or intertwiners on the refined flags. A source/target raw type may be absent. -/
theorem physical_multiplicity_branch {I G J : Type} (H:Graded.Flags I G) (b:I) (den:J→I)
    (ci co:Fin H.count)
    (α:TupleType (poolOfFlags H b den).family.size (poolOfFlags H b den).family.normed)
    (μo μi:J→ℝ) (γ:J→ℝ) (hγ:∀j,0<γ j) (hμ:∀j,μi j=μo j/γ j)
    (K:Matrix (Fin (H.dim co)) (Fin (H.dim ci)) ℂ)
    (hphys:∀j,Kᴴ*((H.block (den j) co)⁻¹*H.block b co)=
      (γ j:ℂ) • (((H.block (den j) ci)⁻¹*H.block b ci)*Kᴴ)) :
    let P := poolOfFlags H b den
    ∃L:Matrix (P.Group ci (α,μi)) (P.Group co (α,μo)) ℂ,
    ∀l:Fin (P.family.size α.out),
      let X := P.sliceAt ci (α,μi) l; let Y := P.sliceAt co (α,μo) l
      let B := H.block b ci; let C := H.block b co
      let A := metricK B X C Y Lᴴ
      (K*metricIso B X=metricIso C Y*A) ∧
      (A*metricRead B X=metricRead C Y*K) ∧
      (∀S:Operator (Fin (H.dim ci)),A*metricState B X S*Aᴴ=metricState C Y (K*S*Kᴴ)) := by
  let P := poolOfFlags H b den
  let B := H.block b ci
  let C := H.block b co
  let Z := root B*Kᴴ*(root C)⁻¹
  have hb := H.faithful b ci
  have hc := H.faithful b co
  have hZ (j) : Z*P.rel co j=(γ j:ℂ) • (P.rel ci j*Z) :=
    twist_intertwiner B _ C _ hb hc Kᴴ (γ j:ℂ) (hphys j)
  obtain ⟨L,hL⟩ := P.two_sided_transport co ci α μo μi γ hγ hμ Z hZ
  refine ⟨L,?_⟩
  intro l
  let X := P.sliceAt ci (α,μi) l
  let Y := P.sliceAt co (α,μo) l
  obtain ⟨hd,hf⟩ := dual_of_twisted B C hb hc X Y K L (hL l).1 (hL l).2
  exact ⟨metric_iso_link B X C Y hc (P.sliceAt_iso _ _ _) K Lᴴ hf,
    metric_read_link B X hb (P.sliceAt_iso _ _ _) C Y K Lᴴ hd,
    metric_branch_state B X hb (P.sliceAt_iso _ _ _) C Y hc (P.sliceAt_iso _ _ _) K Lᴴ hd⟩

/-- Conserved augmented denominator grade for the actual charge (not an
arbitrary scalar chosen per branch). The normal form and basis vector are
literally the same on both sides. -/
theorem PrefixPool.computed_charge_grade {J C:Type} (P:PrefixPool J C) (ci co:C)
    (α:TupleType P.family.size P.family.normed) (μi μo:J→ℝ)
    (hIn:(α,μi)∈Set.range (P.atomTag ci)) (_hOut:(α,μo)∈Set.range (P.atomTag co))
    (l:Fin (P.family.size α.out)) (j:J) (pi pb qi qb:ℝ)
    (hp:0<pi) (hpb:0<pb) (hq:0<qi) (hqb:0<qb) (hμ:μo j=((qi/qb)/(pi/pb))*μi j) :
    Real.log (pi/pb)+Real.log (P.charge (α,μi) l j)=
    Real.log (qi/qb)+Real.log (P.charge (α,μo) l j) := by
  apply physical_log_grade pi pb qi qb (μi j) (μo j) (P.basisWeight (α,μi) l j) hp hpb hq hqb
  · exact P.charge_scale_pos ci ⟨(α,μi),hIn⟩ j
  · exact P.weight_pos (α,μi) l j
  · exact hμ

end Release007.Harmonic

