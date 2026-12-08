import Release007.InductionGradeTransport
import Release007.InductionRestore

/-! §7.3 equations (42)–(43): tilting by a real exponential character and
projecting coarser grades are an actual unital convolution homomorphism, including
collisions. Normalizing yields a probability on exactly the projected shift set;
the old omitted-row distribution of mass one is retained without reweighting. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise
open Induction

variable {A G X Y S : Type*} [AddCommGroup A] [AddCommGroup G]
  [Fintype X] [Fintype Y] [Fintype S]

def charMonomial (φ : A→+G) (L : A→+ℝ) : Multiplicative A →* AddMonoidAlgebra ℝ G where
  toFun a := AddMonoidAlgebra.single (φ a.toAdd) (Real.exp (L a.toAdd))
  map_one' := by change AddMonoidAlgebra.single (φ 0) (Real.exp (L 0))=1; simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by
    change AddMonoidAlgebra.single (φ (a.toAdd+b.toAdd)) (Real.exp (L (a.toAdd+b.toAdd)))=_
    rw [map_add,map_add,Real.exp_add,AddMonoidAlgebra.single_mul_single]

def charProj (φ : A→+G) (L : A→+ℝ) : AddMonoidAlgebra ℝ A →ₐ[ℝ] AddMonoidAlgebra ℝ G :=
  AddMonoidAlgebra.lift ℝ _ A (charMonomial φ L)

theorem charProj_gradePoly (φ : A→+G) (L : A→+ℝ) (a : X→A) (u : X→ℝ) :
    charProj φ L (gradePoly a u) = gradePoly (φ ∘ a) (fun x=>Real.exp (L (a x))*u x) := by
  classical
  simp only [gradePoly,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [charProj,AddMonoidAlgebra.lift_single]
  change (u x) • Finsupp.single (φ (a x)) (Real.exp (L (a x))) = Finsupp.single _ _
  rw [Finsupp.smul_single,smul_eq_mul,mul_comm]
  rfl

def expChar (L : A→+ℝ) : Multiplicative A →* ℝ where
  toFun a := Real.exp (L a.toAdd)
  map_one' := by change Real.exp (L 0)=1;simp
  map_mul' a b := by change Real.exp (L (a.toAdd+b.toAdd))=_;rw [map_add,Real.exp_add]

def charTotal (L : A→+ℝ) : AddMonoidAlgebra ℝ A →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ A (expChar L)

theorem charTotal_gradePoly (L : A→+ℝ) (a : X→A) (u : X→ℝ) :
    charTotal L (gradePoly a u) = tiltMass u a L := by
  simp only [gradePoly,map_sum,tiltMass]
  apply Finset.sum_congr rfl
  intro x _
  rw [charTotal,AddMonoidAlgebra.lift_single]
  exact mul_comm _ _

theorem gradePoly_scale (a : X→A) (u : X→ℝ) (k : ℝ) :
    gradePoly a (fun x=>k*u x) = k • gradePoly a u := by
  simp only [gradePoly,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change Finsupp.single _ (k*u x)=k • Finsupp.single _ (u x)
  rw [Finsupp.smul_single,smul_eq_mul]

theorem gradePoly_support_pos [DecidableEq A] (a : X→A) (u : X→ℝ) (hu : ∀x,0<u x) :
    (gradePoly a u).support=flagSupport a := by
  classical
  ext v
  constructor
  · intro h
    by_contra hn
    have hx (x:X) : a x≠v := fun he=>hn (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he⟩)
    exact Finsupp.mem_support_iff.mp h (by simp [gradePoly_coeff,hx])
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    apply Finsupp.mem_support_iff.mpr
    rw [gradePoly_coeff]
    apply ne_of_gt
    have hh : 0 < (if a x=a x then u x else 0) := by simpa using hu x
    exact hh.trans_le (Finset.single_le_sum (f:=fun y=>if a y=a x then u y else 0)
      (fun y _ => by dsimp only; split_ifs <;> first | exact (hu y).le | exact le_rfl) (Finset.mem_univ x))

theorem projected_tiltRow (φ : A→+G) (L : A→+ℝ) (g:X→A) (c:X→ℝ) :
    gradePoly (φ ∘ g) (tiltRow c g L) = (tiltMass c g L)⁻¹ •
       gradePoly (φ ∘ g) (fun z=>Real.exp (L (g z))*c z) := by
  rw [←gradePoly_scale]
  congr 1
  funext z
  simp only [tiltRow,div_eq_mul_inv,mul_comm (tiltMass c g L)⁻¹]

/-- Actual normalized Eq. (42), not merely the support or unnormalized law.
Assumptions are precisely the prior augmented exact product and old omitted-row
mass normalization. The new shift row is a bona-fide positive probability on
the entire projected finite shift support by the second and third conclusions. -/
theorem projected_restored_distribution [DecidableEq A] [DecidableEq G] [Nonempty S]
    (φ : A→+G) (L : A→+ℝ) (a : X→A) (b : Y→A) (d : S→A)
    (u : X→ℝ) (v : Y→ℝ) (w : S→ℝ) (hw : ∀s,0<w s)
    (hz : tiltMass u a L = 1)
    (hconv : gradePoly b v=gradePoly a u*gradePoly d w) :
    gradePoly (φ ∘ b) (tiltRow v b L) =
        gradePoly (φ ∘ a) (fun x=>Real.exp (L (a x))*u x)*gradePoly (φ ∘ d) (tiltRow w d L) ∧
      (∑ s,tiltRow w d L s)=1 ∧
      (gradePoly (φ ∘ d) (tiltRow w d L)).support=(flagSupport d).image φ := by
  have hnorm := congrArg (charTotal L) hconv
  simp only [map_mul,charTotal_gradePoly,hz,one_mul] at hnorm
  have hm := congrArg (charProj φ L) hconv
  simp only [map_mul,charProj_gradePoly] at hm
  refine ⟨?_,tiltRow_sum _ hw _ _,(gradePoly_support_pos _ _ (tiltRow_pos _ hw _ _)).trans (flagSupport_comp _ _)⟩
  rw [projected_tiltRow φ L b v,projected_tiltRow φ L d w,hnorm,hm,Algebra.mul_smul_comm]

end Release007.Graded
#print axioms Release007.Graded.charProj_gradePoly
#print axioms Release007.Graded.projected_restored_distribution