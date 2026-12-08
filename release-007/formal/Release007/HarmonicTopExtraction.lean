import Release007.HarmonicOccurrenceApex
/-! # Actual tied-prefix extraction on all original occurrences, including lower and exhausted ones -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I X Y N:Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] [Fintype N]
  {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I}

def jointPeak (S:X→OccMemory row ap d u) (p:Table I X) (x:X) (hx:0<(S x).dim) :=
  gradeFactor p row ap u x*(S x).top hx

def boundedJoint (S:X→OccMemory row ap d u) (p:Table I X) (h:ℝ) :=
  ∀x (hx:0<(S x).dim),jointPeak S p x hx ≤h

theorem peak_iff_score (S:X→OccMemory row ap d u) (p:Table I X) (hp:Positive p) (h:ℝ)
    (x:X) (hx:0<(S x).dim) :
    (S x).forest.score=some (intrinsic p row ap u x h) ↔ jointPeak S p x hx=h := by
  rw [(S x).score_top hx,Option.some.injEq]
  change (S x).top hx=h/gradeFactor p row ap u x ↔ gradeFactor p row ap u x*(S x).top hx=h
  rw [eq_div_iff (gradeFactor_pos p hp row ap u x).ne',mul_comm]

def clipBounded (S:X→OccMemory row ap d u) (p:Table I X) (hp:Positive p) (h:ℝ) (bound:boundedJoint S p h)
    (x:X) : ForestClip (S x).forest (intrinsic p row ap u x h) :=
  (S x).forest.clip _ (fun M hM=>by
    obtain ⟨hx,_⟩:=(S x).forest.score_active hM
    have hm:(S x).top hx=M:=Option.some.inj (((S x).score_top hx).symm.trans hM)
    change M≤h/gradeFactor p row ap u x
    rw [le_div_iff₀ (gradeFactor_pos _ hp _ _ _ _),mul_comm,←hm];exact bound x hx)

abbrev PeakFrames (S:X→OccMemory row ap d u) (p:Table I X) (h:ℝ) := (x:X)→ForestClip (S x).forest (intrinsic p row ap u x h)

theorem peak_range (S:X→OccMemory row ap d u) (p:Table I X) (h:ℝ) (C:PeakFrames S p h) (x:X)
    (hx:0<(S x).dim) (he:(S x).forest.score=some (intrinsic p row ap u x h)) :
    LinearMap.range (C x).head.frame.mulVecLin=prefixSpace d u (S x).den (S x).numer ((S x).top hx) := by
  have eq : intrinsic p row ap u x h=(S x).top hx:=Option.some.inj (he.symm.trans ((S x).score_top hx))
  exact ((C x).top_range he).trans (congrArg (fun t => prefixSpace d u (S x).den (S x).numer t) eq)

theorem occurrence_top_pull (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (K:PureChannel S T N)
    (he:RowEvents (weightedRows S p) (weightedRows T q) K) (h:ℝ) (hb:boundedJoint S p h)
    (C:PeakFrames S p h) (B:PeakFrames T q h) (x:X) (y:Y) (n:N) (v:Fin (B y).head.size→ℂ) :
    (K x y n)ᴴ*ᵥ((B y).head.frame*ᵥv)∈LinearMap.range (C x).head.frame.mulVecLin := by
  classical
  by_cases hO:(T y).forest.score=some (intrinsic q row ap u y h)
  · have hy:=((T y).forest.score_active hO).1
    have hT:=peak_range T q h B y hy hO
    have et:= (peak_iff_score T q hq h y hy).mp hO
    by_cases hx:0<(S x).dim
    · have bnd x' (h':0<(S x').dim):jointPeak S p x' h'≤jointPeak T q y hy:=et ▸ hb x' h'
      have k:=occurrence_apex hd hu hs S T p q hp hq K he y hy x hx n bnd
      have vv:(B y).head.frame*ᵥv∈prefixSpace d u (T y).den (T y).numer ((T y).top hy) :=
        hT ▸ (show (B y).head.frame*ᵥv∈LinearMap.range (B y).head.frame.mulVecLin from ⟨v,rfl⟩)
      by_cases hi:(S x).forest.score=some (intrinsic p row ap u x h)
      · rw [peak_range S p h C x hx hi]
        exact k.1 (((peak_iff_score S p hp h x hx).mp hi).trans et.symm) _ vv
      · have hlo : jointPeak S p x hx<jointPeak T q y hy := by
          rw [et]; exact lt_of_le_of_ne (hb x hx) (fun e=>hi ((peak_iff_score S p hp h x hx).mpr e))
        rw [k.2.1 hlo _ vv];exact Submodule.zero_mem _
    · rw [matrix_zero_empty_dom (K x y n) hx,Matrix.conjTranspose_zero,Matrix.zero_mulVec];exact Submodule.zero_mem _
  · rw [(B y).lower_zero hO,Matrix.zero_mulVec,Matrix.mulVec_zero];exact Submodule.zero_mem _

/-- The clipped physical branch intertwines the *compressed* genuine
denominators, from the original exact equations alone. -/
theorem occurrence_top_ratio (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (K:PureChannel S T N)
    (he:RowEvents (weightedRows S p) (weightedRows T q) K) (h:ℝ) (hb:boundedJoint S p h)
    (hdi:∀x,(S x).dim≤d) (hdo:∀y,(T y).dim≤d)
    (C:PeakFrames S p h) (B:PeakFrames T q h) (x:X) (y:Y) (n:N) (j:J) :
    let U:=(C x).head.frame; let V:=(B y).head.frame; let L:=cutK U V (K x y n)
    Lᴴ*((Vᴴ*(T y).den (some j)*V)⁻¹*(Vᴴ*(T y).den none*V))=
    (physicalRatio p q (row none) (fun j=>row (some j)) x y j:ℂ) •
      (((Uᴴ*(S x).den (some j)*U)⁻¹*(Uᴴ*(S x).den none*U))*Lᴴ) := by
  classical
  by_cases hi:(S x).forest.score=some (intrinsic p row ap u x h)
  · by_cases ho:(T y).forest.score=some (intrinsic q row ap u y h)
    · have hx:=((S x).forest.score_active hi).1
      have hy:=((T y).forest.score_active ho).1
      have ex:= (peak_iff_score S p hp h x hx).mp hi
      have ey:= (peak_iff_score T q hq h y hy).mp ho
      have hr:=peak_range S p h C x hx hi
      have ht:=peak_range T q h B y hy ho
      have di:Module.finrank ℂ (Fin (S x).dim→ℂ)≤d:=by simpa using hdi x
      have du:Module.finrank ℂ (Fin (T y).dim→ℂ)≤d:=by simpa using hdo y
      have pdS:((S x).den (some j)).PosDef:=by rw [(S x).denom];exact (S x).pd _
      have pdT:((T y).den (some j)).PosDef:=by rw [(T y).denom];exact (T y).pd _
      have bb x' (h':0<(S x').dim):jointPeak S p x' h'≤jointPeak T q y hy:=ey ▸ hb x' h'
      have k:=occurrence_apex hd hu hs S T p q hp hq K he y hy x hx n bb
      apply cut_inherits_physical_ratio _ _ _ _ pdS pdT _ _ (C x).head.isometry (B y).head.isometry
        (prefix_cut_invariant d u _ _ _ ((S x).top_property hx) di _ hr j)
        (prefix_cut_invariant d u _ _ _ ((T y).top_property hy) du _ ht j) _ _
        (occurrence_top_pull hd hu hs S T p q hp hq K he h hb C B x y n)
      intro v
      apply k.2.2 j
      rw [← ht]
      exact ⟨v,rfl⟩
    · simp only [cutK,(B y).lower_zero ho,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,
        Matrix.zero_mul,smul_zero]
  · simp only [cutK,(C x).lower_zero hi,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,smul_zero]

end Release007.Harmonic
