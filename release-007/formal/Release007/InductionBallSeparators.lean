import Release007.InductionLocalCover
/-! Explicit separating translations in Lemma 4.2. Every exterior ray finds
a good nearby center beating 1+γ, while every bad center is below 1−γ.
The same positive γ works over the whole compact continuum, incl. boundaries. -/
noncomputable section
namespace Release007.Graded
open Set Metric
open scoped BigOperators InnerProductSpace
variable {I:Type*} [Fintype I]
set_option maxHeartbeats 650000

def BallAtlas.shift (A:BallAtlas (EuclideanSpace ℝ I) (exterior I)) (j:Fin A.n):EuclideanSpace ℝ I:=
   (1+(A.radius j)^2) • (A.center j).1

theorem unit_shift_inner (x y:EuclideanSpace ℝ I) (hx:‖x‖=1) (hy:‖y‖=1) (r:ℝ) :
    ⟪x,(1+r^2) • y⟫_ℝ = (1+r^2)*(1-(dist x y)^2/2) := by
  have h:=norm_sub_sq_real x y
  rw [hx,hy,←dist_eq_norm] at h
  rw [real_inner_smul_right];congr 1;linarith

theorem BallAtlas.separators (A:BallAtlas (EuclideanSpace ℝ I) (exterior I)) :
    ∃γ:ℝ,0<γ ∧ ∀x∈exterior I,
      (∃j,dist x (A.center j).1<A.radius j ∧ 1+γ<⟪x,A.shift j⟫_ℝ) ∧
      ∀j,2*A.radius j<dist x (A.center j).1→⟪x,A.shift j⟫_ℝ<1-γ := by
  classical
  let V:Finset ℝ:=insert 1 (Finset.univ.image fun j:Fin A.n=>(A.radius j)^2/4)
  have hv:V.Nonempty:=Finset.insert_nonempty ..
  let γ:=V.min' hv
  have pos:0<γ:=by
    have h:=V.min'_mem hv
    rcases Finset.mem_insert.mp h with e|e
    · exact (by simpa only [γ,e] using (show (0:ℝ)<1 by norm_num))
    · obtain ⟨j,_,he⟩:=Finset.mem_image.mp e
      change 0<V.min' hv;rw [←he];exact div_pos (sq_pos_of_pos (A.positive j)) (by norm_num)
  have small(j:Fin A.n):γ≤(A.radius j)^2/4:=V.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  refine ⟨γ,pos,?_⟩
  intro x hx
  have hx':‖x‖=1:=hx.1
  have form(j:Fin A.n):⟪x,A.shift j⟫_ℝ=(1+(A.radius j)^2)*(1-dist x (A.center j).1^2/2):=
    unit_shift_inner _ _ hx' (A.center j).2.1 _
  constructor
  · obtain ⟨j,hj⟩:=A.cover x hx
    refine ⟨j,hj,?_⟩
    rw [form]
    set r:=A.radius j
    set d:=dist x (A.center j).1
    have rpos:0<r:=A.positive j
    have rs:r<1/4:=A.small j
    have dnn:0≤d:=dist_nonneg
    have h₂:d^2<r^2:=sq_lt_sq' (by linarith) hj
    have r₂:r^2<1/2:=by nlinarith [mul_pos rpos (sub_pos.mpr rs)]
    have mult:=mul_lt_mul_of_pos_left h₂ (show 0<1+r^2 by positivity)
    have rr:=mul_lt_mul_of_pos_left r₂ (sq_pos_of_pos rpos)
    have bound:=small j
    change γ≤r^2/4 at bound
    nlinarith only [bound,mult,rr,sq_pos_of_pos rpos]
  · intro j hj
    rw [form]
    set r:=A.radius j
    set d:=dist x (A.center j).1
    have rpos:0<r:=A.positive j
    have hl:2*r<d:=hj
    have dnn:0≤d:=dist_nonneg
    have sqr:(2*r)^2<d^2:=sq_lt_sq' (by linarith) hl
    have mult:=mul_lt_mul_of_pos_left sqr (show 0<1+r^2 by positivity)
    have bound:=small j
    change γ≤r^2/4 at bound
    nlinarith only [bound,mult,sq_nonneg (r^2),sq_pos_of_pos rpos]

end Release007.Graded
#print axioms Release007.Graded.BallAtlas.separators