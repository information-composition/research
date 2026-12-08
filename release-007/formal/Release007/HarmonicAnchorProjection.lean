import Release007.HarmonicPrefixFlags
import Release007.HarmonicNormalizedFlags
import Release007.InductionAtoms
/-! # Exact push-forward of every weighted anchor atom to external grade and joint height, (23), (27)–(28) -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G A:Type}

abbrev rawMetricZ (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A)
    (k:Fin (normalizedFlags H b den gr).count) : MetricFlag H b den :=
  (Fintype.equivFin (MetricFlag H b den)).symm k

lemma anchor_normalized_trace (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A)
    (k:Fin (normalizedFlags H b den gr).count) :
    ((normalizedFlags H b den gr).block b k).trace=(flagState H b den (rawMetricZ H b den gr k) b).trace := by
  simp only [normalizedFlags,anchorBudget_one,Complex.ofReal_one,inv_one,one_smul,finCoordinates_trace,rawMetricZ]

/-- A per-prefix test function can include any external grade predicate,
physical atom, height cutoff, or multiplicative anchor coefficient.
Every factor label is counted, including all repeated normalized types. -/
theorem anchor_pushforward (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A)
    (test:Fin H.count→ℝ) :
    ∑k,test (rawMetricZ H b den gr k).1*((normalizedFlags H b den gr).block b k).trace.re=
      ∑c,test c*(H.block b c).trace.re := by
  simp only [anchor_normalized_trace]
  let e := (Fintype.equivFin (MetricFlag H b den)).symm
  let f := fun z:MetricFlag H b den => test z.1*(flagState H b den z b).trace.re
  change ∑k,f (e k)=_
  rw [e.sum_comp]
  simp only [MetricFlag,PrefixPool.Flag,Fintype.sum_sigma,f]
  apply Finset.sum_congr rfl
  intro c _
  simp only [←Finset.mul_sum]
  congr 1
  have eq := congrArg Complex.re ((metricPool H b den).anchor_complete c (H.block b c) (H.faithful b c))
  simpa only [flagState,Complex.re_sum] using eq

/-- Test all Cartesian physical×memory pairs with their genuine weights;
reindexing and normalization do not create one copy per previous comparator. -/
theorem cartesian_anchor_pushforward {X:Type} [Fintype X] (H:Graded.Flags I G) (b:I) (den:J→I)
    (gr:MetricFlag H b den→A) (test:X→Fin H.count→ℝ) :
    ∑x,∑k,test x (rawMetricZ H b den gr k).1*((normalizedFlags H b den gr).block b k).trace.re =
    ∑x,∑c,test x c*(H.block b c).trace.re :=
  Finset.sum_congr rfl fun x _ => anchor_pushforward H b den gr (test x)

variable [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ} {H:Graded.Flags I G} {row:Option J→I} {apex:I}

/-- Actual prefix memory carries external grade and logarithm of its strictly
positive intrinsic height, independently of where/can this prefix be acquired. -/
def PrefixChoice.prefixGraded (S:PrefixChoice H row apex d u) : Graded.Flags I (G×ℝ) :=
  S.asFlags fun z => (H.grade z.1,Real.log (S.cell z).height)

/-- Complete augmented memory grade: original external grade, intrinsic
log-height, then every individual log-charge. The index is the full pool,
not just those present in one selected comparison. -/
def PrefixChoice.augGrade (S:PrefixChoice H row apex d u)
    (z:MetricFlag S.prefixGraded (row none) (fun j => row (some j))) : (G×ℝ)×(J→ℝ) :=
  (S.prefixGraded.grade z.1,fun j => Real.log
    ((metricPool S.prefixGraded (row none) (fun j => row (some j))).charge z.2.1.val z.2.2 j))

def PrefixChoice.augFlags (S:PrefixChoice H row apex d u) : Graded.Flags I ((G×ℝ)×(J→ℝ)) :=
  normalizedFlags S.prefixGraded (row none) (fun j => row (some j)) S.augGrade

/-- Literal grade-height projection identity for arbitrary physical moment
and arbitrary external×height atom. Thus subtracting input and output gives
the signed diagnostic projection in (23) and (27), even on invalid sectors. -/
theorem PrefixChoice.anchor_grade_height [AddCommGroup G] [DecidableEq G] (S:PrefixChoice H row apex d u) {X:Type} [Fintype X]
    (physical:X→G×ℝ) (p:X→ℝ) (atom:G×ℝ) :
    (∑x,∑f,(if physical x+(S.augFlags.grade f).1=atom then p x else 0)*
      (S.augFlags.block (row none) f).trace.re)=
      ∑x,∑c,(if physical x+S.prefixGraded.grade c=atom then p x else 0)*(S.prefixGraded.block (row none) c).trace.re := by
  classical
  exact cartesian_anchor_pushforward S.prefixGraded (row none) (fun j => row (some j)) S.augGrade
    (fun x c => if physical x+S.prefixGraded.grade c=atom then p x else 0)

end Release007.Harmonic
