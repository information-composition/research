import Release007.InductionCommonStrict
import Release007.InductionPreparedAtlas
import Release007.InductionGradeBridge
import Release007.InductionGradeOne

/-! The full all-state conclusion, CONDITIONAL SOLELY on the separately
named strict classical gluing theorem (Lemma 4.2). The unary base suffices:
the strong-induction reduction, including equality sectors, also works for two
states. This route does NOT require assuming arbitrary-rank Rellich or an
independent binary theorem. It does not assert that Lemma 4.2 has been proved. -/
noncomputable section
namespace Release007.Graded
open Induction Set Metric
open scoped BigOperators Pointwise
set_option maxHeartbeats 1500000
variable {I X Y r:Type} [Fintype I] [LinearOrder I] [Fintype X] [Fintype Y] [DecidableEq (r→ℤ)] [Nonempty X] [Nonempty Y]
open PacketBank

theorem positive_step (gt:1<Fintype.card I) (hG:StrictGluing I)
    (ih:∀m,0 < m → m < Fintype.card I → SelectedGradeStatement m) (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a:X → r → ℤ) (b:Y → r → ℤ) (H:Flags I (r→ℤ)) (U:Set (r→ℤ)) (hc:∀t∈U,quantumSector P Q a b H t):
    SelectedReplacement P Q a b H U := by
  classical
  letI:Nonempty I:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,hS,sig,A,M,hM⟩:=prepared_atlas P Q hp hq a b H U hc ih
  let H₀:=uniformPad H S hS
  let Hstar':=Hstar M H₀
  let U':=Valid M
  let s:={s:(r→ℤ)//s∈S}
  let v:s → r → ℤ:=Subtype.val
  let u:=uniformDummy I S
  have sv:flagSupport v=S:=carrier_support S
  have Spos:Nonempty s:=⟨⟨hS.choose,hS.choose_spec⟩⟩
  letI:=Spos
  have sH:=valid_sig M hp hq H₀ sig
  let B:=(fun k:RowPairs I=>secondaryPack (ih (Fintype.card I-1) (by omega) (by omega)) P Q hp hq a b Hstar' U' sH.raw k)
  obtain ⟨W,wh,wmap⟩:=common_strict hG hp hq A M hM H₀ rfl sig B
  letI:=inhab M
  let d:=extGrade v (dg M)
  let weights:=product u (rwgt M)
  have us:U'=erosion U (flagSupport d):=by dsimp only [d];rw [support_pair,sv,erosion_add];rfl
  have sh:flagSupport Hstar'.grade=flagSupport H.grade+flagSupport d:=by
    dsimp only [Hstar',d];rw [Hstar_support M H₀ rfl,Common,support_pair,sv]
    exact (congrArg (fun E:Finset (r→ℤ)=>E+flagSupport (dg M)) (uniformPad_support H S hS)).trans (add_assoc ..)
  have mh(i:I):gradePoly Hstar'.grade (traceTable Hstar' i)=gradePoly H.grade (traceTable H i)*gradePoly d (weights i):=by
    dsimp only [Hstar'];rw [Hstar_mass M H₀]
    have hv:=padFlags_trace_poly H v u (uniformDummy_pos S hS) (uniformDummy_norm S hS) i
    change gradePoly H₀.grade (traceTable H₀ i)*_=_
    rw [show gradePoly H₀.grade (traceTable H₀ i)=_ from hv]
    have hw:=gradePoly_mul v (dg M) (u i) (rwgt M i)
    rw [show gradePoly d (weights i)=_ from hw,mul_assoc]
  letI:Nonempty (Fin Hstar'.count):=⟨⟨0,flags_count_pos Hstar'⟩⟩
  letI:Nonempty (Sigma W.label):=let c:=Classical.choice (inferInstance:Nonempty (Fin Hstar'.count));⟨⟨c,Classical.choice (W.inhabitedLabel c)⟩⟩
  exact SecondaryPack.finish B H U d weights
    (product_pos u _ (uniformDummy_pos S hS) (pos M)) (product_norm u _ (uniformDummy_norm S hS) (norm M)) us sh mh
    (flagGrades Hstar'.grade W.label) (flagRows W.row) W.field_pos
    (W.total_mass _ wh Hstar'.normalized) (W.support _) (W.grade_mass _ _ wh) wmap

theorem selected_of_strict (gl:∀n,1 < n → StrictGluing (Fin n)) : ∀n,0 < n → SelectedGradeStatement n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2:1<n
    · intro r m l hm hl P Q a b H U hp hq hqmap
      letI:Nonempty (Fin m):=⟨⟨0,hm⟩⟩
      letI:Nonempty (Fin l):=⟨⟨0,hl⟩⟩
      apply positive_step (I:=Fin n) (by simpa using h2) (gl n h2) _ P Q hp hq a b H U hqmap
      intro k hk hlt;exact ih k (by simpa using hlt) hk
    · have e:n=1:=by omega
      subst n;exact selectedGrade_one

theorem both_of_strict (gl:∀n,1 < n → StrictGluing (Fin n)):Theorem1Statement ∧ Theorem2Statement:=
  both_of_selected (selected_of_strict gl)

end Release007.Graded
#print axioms Release007.Graded.positive_step
#print axioms Release007.Graded.both_of_strict