import Release007.InductionChartRestriction
import Release007.InductionNeutralConservation

/-! Reduce an arbitrary family of heterogeneous Kraus arrows and their
adjoints at once. The family's index need not be finite: finite-dimensional
irreducible frames suffice. No dynamics are sampled or replaced. -/
noncomputable section
namespace Release007.Induction.FlagChart
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
variable {C N V D0:Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [Fintype D0] [DecidableEq D0]
    {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]
variable {J:FlagChart C D V} {L:Matrix V D0 ℂ}

def Cut.arrow (J':Cut J L) {a b:C} (M:Matrix (D b) (D a) ℂ) :=
  (J'.original b)ᴴ*M*J'.original a

theorem Cut.arrow_adjoint (J':Cut J L) {a b:C} (M:Matrix (D b) (D a) ℂ) :
    J'.arrow Mᴴ=(J'.arrow M)ᴴ := by simp only [arrow,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem Cut.incPull (J':Cut J L) (c:C) : (J.inc c)ᴴ*L=J'.original c*(J'.chart.inc c)ᴴ := by
  simpa only [Matrix.conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose (J'.pull c)

theorem Cut.compress_embed (J':Cut J L) {a b:C} (M:Matrix (D b) (D a) ℂ) :
    Lᴴ*J.embed M*L=J'.chart.embed (J'.arrow M) := by
  calc _=(Lᴴ*J.inc b)*M*((J.inc a)ᴴ*L) := by simp only [embed,Matrix.mul_assoc]
       _=_ := by rw [J'.pull,J'.incPull]; simp only [embed,arrow,Matrix.mul_assoc]

theorem Cut.compress_projection (J':Cut J L) (a:C) :
    Lᴴ*J.projection a*L=J'.chart.projection a := by
  calc _=(Lᴴ*J.inc a)*((J.inc a)ᴴ*L) := by simp only [projection,Matrix.mul_assoc]
       _=_ := by rw [J'.pull,J'.incPull]; simp only [Matrix.mul_assoc,←Matrix.mul_assoc (J'.original a)ᴴ (J'.original a) _,
         J'.iso,Matrix.one_mul,projection]

theorem Cut.reduces (J':Cut J L) {a b:C} (M:Matrix (D b) (D a) ℂ)
    (h:J.embed M*L=L*(Lᴴ*J.embed M*L)) : M*J'.original a=J'.original b*J'.arrow M := by
  have hu (j:C):(J.inc j)ᴴ*(J.inc j)=1:=J.gram j
  have hv (j:C):(J'.chart.inc j)ᴴ*(J'.chart.inc j)=1:=J'.chart.gram j
  calc _=(J.inc b)ᴴ*(J.embed M*(L*J'.chart.inc a)) := by
          rw [J'.square]; simp only [embed,Matrix.mul_assoc,←Matrix.mul_assoc (J.inc a)ᴴ (J.inc a) _,
            ←Matrix.mul_assoc (J.inc b)ᴴ (J.inc b) _,hu,Matrix.one_mul]
       _=(J.inc b)ᴴ*L*((Lᴴ*J.embed M*L)*J'.chart.inc a) := by
          rw [←Matrix.mul_assoc (J.embed M),h]; simp only [Matrix.mul_assoc]
       _=_ := by
          rw [J'.incPull,J'.compress_embed]
          simp only [embed,Matrix.mul_assoc,hv,Matrix.mul_one,
            ←Matrix.mul_assoc (J'.chart.inc b)ᴴ (J'.chart.inc b) _,Matrix.one_mul]

def arrows (J:FlagChart C D V) (s t:N→C) (M:(n:N)→Matrix (D (t n)) (D (s n)) ℂ) : C ⊕ (N⊕N) → Operator V
  | .inl c => J.projection c
  | .inr (.inl n) => J.embed (M n)
  | .inr (.inr n) => J.embed (M n)ᴴ

theorem arrows_closed (J:FlagChart C D V) (s t:N→C) (M:(n:N)→Matrix (D (t n)) (D (s n)) ℂ) :
    StarClosed (arrows J s t M) := by
  rintro (c|(n|n))
  · exact ⟨.inl c,by simp only [arrows,projection,conjTranspose_mul,conjTranspose_conjTranspose]⟩
  · exact ⟨.inr (.inr n),by simp only [arrows,embed,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]⟩
  · exact ⟨.inr (.inl n),by simp only [arrows,embed,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]⟩

/-- The only Hermitian family conserved by all reduced arrows is one common
scalar. Specializing to the explicit neutral Gram family enforces orthogonality
of all the computed log-ratio projectors on every nonzero flag. -/
theorem Cut.conserved_scalar [Nonempty D0] (J':Cut J L) (s t:N→C) (M:(n:N)→Matrix (D (t n)) (D (s n)) ℂ)
    (hi:Analytic.Schur.Irreducible (compress L (arrows J s t M)))
    (B:(c:C)→Operator (Fin (J'.size c))) (hb:∀c,(B c).IsHermitian)
    (hm:∀n,B (t n)*J'.arrow (M n)=J'.arrow (M n)*B (s n)) :
    ∃r:ℂ,∀c,B c=r • (1:Operator (Fin (J'.size c))) := by
  have hcomm (v:C⊕(N⊕N)):J'.chart.pack B*compress L (arrows J s t M) v=
      compress L (arrows J s t M) v*J'.chart.pack B := by
    rcases v with c|(n|n)
    · change J'.chart.pack B*(Lᴴ*J.projection c*L)=(Lᴴ*J.projection c*L)*J'.chart.pack B
      rw [J'.compress_projection]; exact J'.chart.pack_projection B c
    · change J'.chart.pack B*(Lᴴ*J.embed (M n)*L)=(Lᴴ*J.embed (M n)*L)*J'.chart.pack B
      rw [J'.compress_embed]; exact J'.chart.pack_embed B _ (hm n)
    · change J'.chart.pack B*(Lᴴ*J.embed (M n)ᴴ*L)=(Lᴴ*J.embed (M n)ᴴ*L)*J'.chart.pack B
      have ha := congrArg Matrix.conjTranspose (hm n)
      rw [J'.compress_embed]; apply J'.chart.pack_embed B
      simpa only [J'.arrow_adjoint,conjTranspose_mul,(hb _).eq] using ha.symm
  obtain ⟨r,hr⟩:=Analytic.Schur.scalar_commutant _ hi (J'.chart.pack B) hcomm
  refine ⟨r,fun c=>?_⟩
  calc B c=(J'.chart.inc c)ᴴ*(J'.chart.pack B*J'.chart.inc c) := by
         rw [J'.chart.pack_inc,←Matrix.mul_assoc,J'.chart.gram,Matrix.one_mul]
       _=_ := by rw [hr,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,J'.chart.gram]

end Release007.Induction.FlagChart
#print axioms Release007.Induction.FlagChart.Cut.conserved_scalar