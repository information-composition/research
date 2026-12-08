import Release007.HarmonicRawClassicalIso
import Release007.HarmonicRawUnlift
/-! # Exact large-sample comparison gives a single-copy finite faithful catalyst (FFHT, Remark 21) -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw
namespace Experiment
variable {I:Type} [Fintype I] [DecidableEq I]
/-- Geometric disjoint sum: each branch contains one fewer total system than the power channel. -/
def pool (A B:Experiment I):ℕ→Experiment I
  | 0=>one
  | n+1=>(A.power (n+1)).plus (B.times (pool A B n))

structure Telescoping (A B:Experiment I) (n:ℕ) where
  middle : Experiment I
  source : Iso (A.times (pool A B n)) ((A.power (n+1)).plus middle)
  target : Iso (B.times (pool A B n)) ((B.power (n+1)).plus middle)

def telescope (A B:Experiment I):(n:ℕ)→Telescoping A B n
  | 0=>⟨zero,(mulComm A one).trans (addZero (A.power 1)),(mulComm B one).trans (addZero (B.power 1))⟩
  | n+1=>by
    let Z:=pool A B n
    let V:=telescope A B n
    let P:=A.power (n+1)
    let Q:=B.power (n+1)
    let M:=V.middle
    refine ⟨B.times (A.times Z),?_,?_⟩
    · exact (distribute A P (B.times Z)).trans ((mulComm A P).plus (frontSwap A B Z))
    · exact (distribute B P (B.times Z)).trans <|
        ((Iso.refl _).plus ((Iso.refl B).times V.target)).trans <|
        ((Iso.refl _).plus (distribute B Q M)).trans <|
        (plusSwap (B.times P) (B.times Q) (B.times M)).trans <|
        (mulComm B Q).plus (((distribute B P M).symm).trans ((Iso.refl B).times V.source.symm))

theorem pool_pos (A B:Experiment I) (ha:Positive A.law) (hb:Positive B.law) (n:ℕ):
    Positive (pool A B n).law:=by
  induction n with
  | zero=>intro i z;exact zero_lt_one
  | succ n ih=>
    rintro i (z|⟨y,z⟩)
    · exact tensor_pos _ ha _ _ _
    · exact mul_pos (hb i y) (ih i z)
theorem pool_mass (A B:Experiment I) (ha:Normalized A.law) (hb:Normalized B.law) (n:ℕ) (i:I):
    mass (pool A B n).law i=n+1:=by
  induction n with
  | zero=>simp [pool,one,mass]
  | succ n ih=>
    change (∑z:(A.power (n+1)).letters⊕(B.times (pool A B n)).letters,
        Sum.elim ((A.power (n+1)).law i) ((B.times (pool A B n)).law i) z)=_
    rw [Fintype.sum_sum_type]
    change mass (tensor A.law (n+1)) i+mass (product B.law (pool A B n).law) i=_
    rw [mass_product,tensor_mass _ ha,show mass B.law i=1 from hb i,ih]
    push_cast;ring

theorem power_to_catalyst [Nonempty I] (A B:Experiment I) (ha:Positive A.law) (hb:Positive B.law)
    (na:Normalized A.law) (nb:Normalized B.law) (n:ℕ) (h:Markov (A.power (n+1)) (B.power (n+1))) :
    FaithfulReplacement A.law B.law:=by
  let T:=pool A B n
  let D:Table I T.letters:=fun i f=>(1/(n+1:ℝ))*T.law i f
  let s:=telescope A B n
  have hcomp:Markov (A.times T) (B.times T):=(h.plus_identity s.middle).transport s.source s.target
  obtain ⟨K,sk,exactK⟩:=hcomp
  have hc:0<(1/(n+1:ℝ)):=by positivity
  have dn:Normalized D:=by
    intro i;change (∑f,(1/(n+1:ℝ))*T.law i f)=1
    rw [←Finset.mul_sum,show (∑f,T.law i f)=(n:ℝ)+1 from pool_mass A B na nb n i]
    field_simp
  have dp:Positive D:=fun i f=>mul_pos hc (pool_pos A B ha hb n i f)
  haveI:Nonempty T.letters:=by
    by_contra he
    haveI:IsEmpty T.letters:=not_nonempty_iff.mp he
    exact (zero_ne_one : (0:ℝ)≠1) (by simpa using dn (Classical.choice ‹Nonempty I›))
  apply recode A.law B.law D K dp dn ⟨sk.1,fun z=>(sk.2 z).le⟩ _ (fun _=>sk)
  intro i y
  have e:=congrArg ((1/(n+1:ℝ))*·) (exactK i y)
  simp only [Finset.mul_sum] at e
  change (∑x,A.law i x.1*((1/(n+1:ℝ))*T.law i x.2)*K x y)=B.law i y.1*((1/(n+1:ℝ))*T.law i y.2)
  change (∑x,1/(n+1:ℝ)*(A.law i x.1*T.law i x.2*K x y))=1/(n+1:ℝ)*(B.law i y.1*T.law i y.2) at e
  convert e using 1 <;> first | apply Finset.sum_congr rfl;intro x _;ring | ring

end Experiment

/-- Literal large-sample conclusion of the external FFHT Theorem 19; no eventual approximate comparison. -/
def LargeSampleComparison (I:Type) [Fintype I] [DecidableEq I]:Prop:=
  ∀(X Y:Type) [fx:Fintype X] [fy:Fintype Y] [Nonempty X] [Nonempty Y] (p:Table I X) (q:Table I Y),
    Positive p → Positive q → Normalized p → Normalized q → Tests p q → ∀ᶠ n:ℕ in Filter.atTop,
      Experiment.Markov ((⟨X,fx,p⟩:Experiment I).power n) ((⟨Y,fy,q⟩:Experiment I).power n)

theorem normalized_of_large_sample {I:Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (large:LargeSampleComparison I):NormalizedComparison I:=by
  intro X Y fx fy nx ny p q hp hq np nq tests
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp (large X Y p q hp hq np nq tests)
  exact Experiment.power_to_catalyst ⟨X,fx,p⟩ ⟨Y,fy,q⟩ hp hq np nq N (hN (N+1) (Nat.le_succ _))

end Release007.StrictRaw
#print axioms Release007.StrictRaw.Experiment.power_to_catalyst
#print axioms Release007.StrictRaw.normalized_of_large_sample

