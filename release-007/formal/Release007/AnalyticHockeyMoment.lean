import Release007.AnalyticHockeyMellin
import Release007.AnalyticRayPOVM
import Release007.AnalyticQuantumNetBound
/-! # Actual noncommuting hockey-stick profiles: absolute integrability,
rank-one and order bounds, and exact separate homogeneity. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge
variable {I:Type*} [Fintype I] [DecidableEq I]

def curve (A B:Mat I) (s:ℝ) := (cfc (fun x:ℝ=>max x 0) (A-s • B)).trace.re
def moment (t:ℝ) (A B:Mat I) := mellin t (curve A B)
theorem curve_eq {A B:Mat I} (hA:A.IsHermitian) (hB:B.IsHermitian) (s:ℝ) :
    curve A B s=hingeProfile hA hB s := trace_cfc_real (pencil_hermitian hA hB s) _

theorem projector_pair_pos {X B:Mat I} (hX:X.IsHermitian) (hB:B.PosSemidef) :
    0≤(positiveProjector hX*B).trace.re := by
  let E:=positiveProjector hX
  have h:0≤(E*B*Eᴴ).trace.re := (Complex.nonneg_iff.1 (hB.mul_mul_conjTranspose_same E).trace_nonneg).1
  change 0≤(E*B).trace.re
  have hs:Eᴴ=E:=(projector_attains hX).1.1.isHermitian
  rw [hs,Matrix.trace_mul_cycle,(projector_attains hX).2.1] at h
  exact h

theorem curve_test {A B:Mat I} (hA:A.IsHermitian) (hB:B.IsHermitian) (s:ℝ) :
    let E:=positiveProjector (pencil_hermitian hA hB s)
    curve A B s=(E*A).trace.re-s*(E*B).trace.re := by
  intro E
  rw [curve_eq hA hB,hingeProfile,←(projector_attains (pencil_hermitian hA hB s)).2.2,
    effect_pencil]

theorem curve_nonneg {A B:Mat I} (hA:A.IsHermitian) (hB:B.IsHermitian) (s:ℝ) :
    0≤curve A B s := by
  rw [curve_eq hA hB]
  exact Finset.sum_nonneg fun _ _=>le_max_right _ _

theorem curve_admissible [Nonempty I] {A B:Mat I} (hA:A.PosDef) (hB:B.PosDef) :
    Admissible (curve A B) := by
  have e:curve A B=hingeProfile hA.1 hB.1 := funext (curve_eq hA.1 hB.1)
  refine ⟨e ▸ hinge_continuous hA.1 hB.1,curve_nonneg hA.1 hB.1,⟨A.trace.re,?_⟩,?_⟩
  · intro x hx
    let hX:=pencil_hermitian hA.1 hB.1 x
    have up := true_positive_trace hA.1 _ (projector_attains hX).1
    rw [positiveTrace_of_nonneg _ hA.posSemidef] at up
    have nn:=projector_pair_pos hX hB.posSemidef
    rw [curve_test hA.1 hB.1]
    exact (sub_le_self _ (mul_nonneg hx.le nn)).trans up
  · obtain ⟨_,_,r,hr,_,h⟩:=genuine_outer_tails hA hB
    exact ⟨r,hr,fun x hx=>(curve_eq hA.1 hB.1 x).trans (h x hx)⟩

theorem scalar_admissible {a b:ℝ} (ha:0<a) (hb:0<b) : Admissible (fun s=>max (a-s*b) 0) := by
  refine ⟨(continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const,fun _=>le_max_right _ _,
    ⟨a,fun x hx=>max_le (sub_le_self _ (mul_nonneg hx.le hb.le)) ha.le⟩,a/b,div_pos ha hb,?_⟩
  intro x hx
  exact max_eq_right (sub_nonpos.2 ((div_le_iff₀ hb).1 hx))

theorem ray_le_posTrace {X:Mat I} (hX:X.IsHermitian) (v:UnitRay I) : rayValue X v≤positiveTrace hX := by
  let w:=(((star hX.eigenvectorUnitary:unitary (Mat I)):Mat I)*ᵥ(v:I→ℂ))
  have hw:∑i,Complex.normSq (w i)=1:=(ray_unitary _ _).trans v.2
  have hn (i:I):Complex.normSq (w i)≤1:=hw ▸ Finset.single_le_sum (fun i _=>Complex.normSq_nonneg (w i)) (Finset.mem_univ i)
  rw [ray_spectrum hX]
  apply Finset.sum_le_sum;intro i _
  change Complex.normSq (w i)*hX.eigenvalues i≤max _ 0
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (Complex.normSq_nonneg _)).trans
    (by simpa using mul_le_mul_of_nonneg_right (hn i) (le_max_right (hX.eigenvalues i) 0))

theorem moment_ray_lower [Nonempty I] {A B:Mat I} (hA:A.PosDef) (hB:B.PosDef) {t:ℝ}
    (ht:0<t) (v:UnitRay I) :
    rayValue A v*(rayValue A v/rayValue B v)^t≤moment t A B := by
  rw [←mellin_scalar (ray_pos hA v) (ray_pos hB v) ht]
  apply mellin_mono (scalar_admissible (ray_pos hA v) (ray_pos hB v)) (curve_admissible hA hB) ht
  intro x _
  refine max_le ?_ (curve_nonneg hA.1 hB.1 x)
  rw [curve_eq hA.1 hB.1]
  simpa only [ray_sub,ray_smul] using ray_le_posTrace (pencil_hermitian hA.1 hB.1 x) v

theorem moment_order_upper [Nonempty I] {A B:Mat I} (hA:A.PosDef) (hB:B.PosDef) {t R:ℝ}
    (ht:0<t) (hR:0<R) (hor:A≤R • B) : moment t A B≤A.trace.re*R^t := by
  have ha:0<A.trace.re:=(Complex.pos_iff.mp hA.trace_pos).1
  have hb:=div_pos ha hR
  have e:A.trace.re/(A.trace.re/R)=R:=by field_simp
  rw [←e,←mellin_scalar ha hb ht]
  apply mellin_mono (curve_admissible hA hB) (scalar_admissible ha hb) ht
  intro x hx
  let hX:=pencil_hermitian hA.1 hB.1 x
  let E:=positiveProjector hX
  let a:=(E*A).trace.re
  let b:=(E*B).trace.re
  have upper : a≤A.trace.re := (true_positive_trace hA.1 E (projector_attains hX).1).trans_eq
    (positiveTrace_of_nonneg _ hA.posSemidef)
  have ab:a≤R*b := by
    have h:=projector_pair_pos hX (Matrix.le_iff.mp hor)
    simpa [a,b,E,Matrix.mul_sub,Matrix.mul_smul,sub_nonneg] using h
  have nn:0≤b:=projector_pair_pos hX hB.posSemidef
  rw [curve_test hA.1 hB.1]
  change a-x*b≤_
  by_cases h:x≤R
  · apply le_trans _ (le_max_left _ 0)
    have cx:0≤1-x/R:=sub_nonneg.2 ((div_le_one hR).2 h)
    have aR:a/R≤b:=(div_le_iff₀ hR).2 (by simpa [mul_comm] using ab)
    have v:=mul_le_mul_of_nonneg_left aR hx.le
    have w:=mul_le_mul_of_nonneg_left upper cx
    calc
      a-x*b≤a-x*(a/R):=sub_le_sub_left v a
      _=(1-x/R)*a:=by ring
      _≤(1-x/R)*A.trace.re:=w
      _=A.trace.re-x*(A.trace.re/R):=by ring
  · exact (sub_nonpos.2 (ab.trans (mul_le_mul_of_nonneg_right (le_of_not_ge h) nn))).trans (le_max_right _ _)

theorem moment_scale {A B:Mat I} (hA:A.PosDef) (hB:B.PosDef) (t:ℝ) {a b:ℝ} (ha:0<a) (hb:0<b) :
    moment t (a • A) (b • B)=a*(a/b)^t*moment t A B := by
  unfold moment
  rw [←mellin_smul_shift (curve A B) t ha hb]
  congr 1
  funext s
  rw [curve_eq (hA.smul ha).1 (hB.smul hb).1,curve_eq hA.1 hB.1]
  let M:=A-(s/(a/b)) • B
  have e:a • A-s • (b • B)=a • M:=by
    simp only [M,smul_sub,smul_smul];congr 1;congr 1;field_simp
  unfold hingeProfile
  exact (positiveTrace_congr _ _ e).trans (positiveTrace_scale (pencil_hermitian hA.1 hB.1 _) ha.le)

#print axioms moment_ray_lower
#print axioms moment_order_upper
#print axioms moment_scale
end Release007.Analytic.Hockey