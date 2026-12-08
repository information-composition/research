import Release007.AnalyticRayleigh
import Mathlib.Algebra.Order.Floor.Semiring
/-! # Finite polynomial-size internal nets on complex unit rays
Occupancy representatives are actual unit vectors, not grid points possibly
off the sphere. Empty cells may repeat one chosen ray. -/
noncomputable section
open Matrix Set
open scoped BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I D X : Type*}

/-- Quantize a coordinate in [-1,1] at mesh 1/n. -/
def boxBin (n : ℕ) (x : ℝ) (hx : |x|≤1) : Fin (2*n+1) :=
  ⟨⌊(x+1)*n⌋₊,by
    apply Nat.lt_succ_of_le
    have h : (x+1)*(n:ℝ)≤((2*n:ℕ):ℝ) := by push_cast; nlinarith [(abs_le.1 hx).2,mul_nonneg (by linarith [(abs_le.1 hx).2] : 0≤1-x) (Nat.cast_nonneg n : 0≤(n:ℝ))]
    exact Nat.floor_le_of_le h⟩

theorem boxBin_close (n : ℕ) (hn : 0<n) {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1)
    (he : boxBin n x hx=boxBin n y hy) : |x-y|≤1/n := by
  have he' := congrArg Fin.val he
  change ⌊(x+1)*(n:ℝ)⌋₊=⌊(y+1)*(n:ℝ)⌋₊ at he'
  have h₁:=Nat.floor_le (show 0≤(x+1)*(n:ℝ) by exact mul_nonneg (by linarith [(abs_le.1 hx).1]) (Nat.cast_nonneg _))
  have h₂:=Nat.floor_le (show 0≤(y+1)*(n:ℝ) by exact mul_nonneg (by linarith [(abs_le.1 hy).1]) (Nat.cast_nonneg _))
  have h₃:=Nat.lt_floor_add_one ((x+1)*(n:ℝ))
  have h₄:=Nat.lt_floor_add_one ((y+1)*(n:ℝ))
  rw [he'] at h₁ h₃
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [abs_le]
  constructor
  · rw [←neg_div]
    apply (div_le_iff₀ hn').2
    linarith
  · apply (le_div_iff₀ hn').2
    linarith

/-- A coordinate-indexed collection of occupied-cell representatives; its total
cardinality, WITH all unused cells, is at most (2n+1)^|D|. -/
theorem boxNet [Nonempty X] (u : X→D→ℝ) (hu : ∀x i,|u x i|≤1) (n : ℕ) (hn : 0<n) :
    ∃ V : (D→Fin (2*n+1))→X, ∀x : X,∃k,∀i,|u x i-u (V k) i|≤1/n := by
  classical
  let code (x : X) (i : D) := boxBin n (u x i) (hu x i)
  let V (k : D→Fin (2*n+1)) := if h : ∃y,code y=k then Classical.choose h else Classical.choice (inferInstance : Nonempty X)
  refine ⟨V,fun x=>⟨code x,?_⟩⟩
  have hr : ∃y,code y=code x := ⟨x,rfl⟩
  have he : code (V (code x))=code x := by simp only [V,dif_pos hr];exact Classical.choose_spec hr
  exact fun i=>boxBin_close n hn (hu _ _) (hu _ _) (congrFun he i).symm

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem ray_coordinate_norm (v : UnitRay I) (j : I) : ‖(v:I→ℂ) j‖≤1 := by
  have h : Complex.normSq ((v:I→ℂ) j)≤rayMass (v:I→ℂ) :=
    Finset.single_le_sum (fun i _=>Complex.normSq_nonneg ((v:I→ℂ) i)) (Finset.mem_univ j)
  rw [v.2,Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg ((v:I→ℂ) j)]

theorem ray_single_mass (i : I) : rayMass (Pi.single i (1:ℂ))=1 := by
  classical
  simp only [rayMass,Pi.single_apply]
  simp [apply_ite Complex.normSq]

instance unitRay_nonempty [Nonempty I] : Nonempty (UnitRay I) := by
  let i : I := Classical.choice (inferInstance : Nonempty I)
  exact ⟨⟨Pi.single i 1,ray_single_mass i⟩⟩

abbrev RayGrid (I : Type*) (n : ℕ) := (I×Bool)→Fin (2*n+1)

theorem rayGrid_card (n : ℕ) : Fintype.card (RayGrid I n)=(2*n+1)^(2*Fintype.card I) := by
  simp [RayGrid,Nat.mul_comm]

theorem unitRay_net [Nonempty I] (n : ℕ) (hn : 0<n) :
    ∃V : RayGrid I n→UnitRay I,∀v : UnitRay I, ∃k,∀j : I,‖(v:I→ℂ) j-((V k):I→ℂ) j‖≤2/n := by
  let u (v : UnitRay I) (p : I×Bool) := if p.2 then ((v:I→ℂ) p.1).im else ((v:I→ℂ) p.1).re
  have hu (v : UnitRay I) (p : I×Bool) : |u v p|≤1 := by
    unfold u;split
    · exact (Complex.abs_im_le_norm _).trans (ray_coordinate_norm _ _)
    · exact (Complex.abs_re_le_norm _).trans (ray_coordinate_norm _ _)
  obtain ⟨V,hV⟩ := boxNet u hu n hn
  refine ⟨V,?_⟩
  intro v
  obtain ⟨k,hk⟩:=hV v
  refine ⟨k,fun j=>?_⟩
  have hh:=Complex.norm_le_abs_re_add_abs_im ((v:I→ℂ) j-((V k):I→ℂ) j)
  have h₁:=hk (j,false)
  have h₂:=hk (j,true)
  simp only [u,ite_false,Bool.false_eq_true,ite_true] at h₁ h₂
  simp only [Complex.sub_re,Complex.sub_im] at hh
  exact hh.trans ((add_le_add h₁ h₂).trans_eq (by ring))

#print axioms unitRay_net
end Release007.Analytic.QuantumHinge