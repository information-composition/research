import Release007.HarmonicRealizedLevel
import Release007.InductionHeights
/-! # Lifting from residual coordinates and the finite-dimensional termination measure -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I X Y N:Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] [Fintype N]
variable {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I}

theorem empty_target_realized (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u)
    (p:Table I X) (q:Table I Y) (v:ℝ) (ho:∀y,(levelCell T q y v).frame=0) :
    LevelRealized S T p q v N := by
  let K:Channel (fun x=>Fin (levelCell S p x v).size) (fun y=>Fin (levelCell T q y v).size) N:=
    fun _ _ _=>0
  refine ⟨K,?_,?_,?_⟩
  · intro x
    simp only [channelEffect,K,Matrix.conjTranspose_zero,Matrix.zero_mul,Finset.sum_const_zero,sub_zero]
    exact Matrix.PosSemidef.one
  · intro i y
    simp only [K,Matrix.zero_mul,Finset.sum_const_zero,onCell,ho y,Matrix.conjTranspose_zero,smul_zero]
  · intro x y n j
    simp only [K,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,smul_zero]

lemma forest_above_zero {n A H} (f:PrefixForest d u n A H) (θ:ℝ) (h:∀v,f.score=some v→v<θ) :
    (f.atLevel θ).frame=0 := by
  cases f with
  | empty => rfl
  | @active n A H M hn t =>
    dsimp only [PrefixForest.atLevel]
    exact (congrArg (fun c:PrefixCell n=>c.frame=0) (t.above_empty θ (h M rfl))).mpr rfl

theorem source_above_zero (S:X→OccMemory row ap d u) (p:Table I X) (hp:Positive p) (v:ℝ)
    (h:∀x (hx:0<(S x).dim),jointPeak S p x hx<v) (x:X) : (levelCell S p x v).frame=0 := by
  apply forest_above_zero
  intro m hm
  have hx:=((S x).forest.score_active hm).1
  have em:(S x).top hx=m:=Option.some.inj (((S x).score_top hx).symm.trans hm)
  rw [←em,lt_div_iff₀ (gradeFactor_pos p hp row ap u x),mul_comm]
  exact h x hx

theorem residue_erased_atom (S:X→OccMemory row ap d u) (p:Table I X) (h:ℝ)
    (C:PeakFrames S p h) : anchorAtom (fun x=>(S x).residue (C x)) p h=0 := by
  apply Finset.sum_eq_zero
  intro x _
  have hz:=forest_above_zero (C x).rest (intrinsic p row ap u x h) (C x).below
  change p _ x*(((C x).rest.atLevel (intrinsic p row ap u x h)).amount _).re=0
  simp only [PrefixCell.amount,hz,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re,mul_zero]

theorem lift_residue (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (h v:ℝ) (hv:v≠h)
    (C:PeakFrames S p h) (B:PeakFrames T q h)
    (hh:LevelRealized (fun x=>(S x).residue (C x)) (fun y=>(T y).residue (B y)) p q v N) :
    LevelRealized S T p q v N := by
  let S':=fun x=>(S x).residue (C x)
  let T':=fun y=>(T y).residue (B y)
  let U:=fun x=>levelCell S' p x v
  let V:=fun y=>levelCell T' q y v
  have eu:(fun x=>levelCell S p x v)=fun x=>(U x).into (C x).tail (C x).tailIso := by
    funext x
    exact (C x).at_other _ (fun e=>hv ((div_left_inj' (gradeFactor_pos p hp row ap u x).ne').mp e))
  have ev:(fun y=>levelCell T q y v)=fun y=>(V y).into (B y).tail (B y).tailIso := by
    funext y
    exact (B y).at_other _ (fun e=>hv ((div_left_inj' (gradeFactor_pos q hq row ap u y).ne').mp e))
  change RealizedOn S' T' p q U V N at hh
  unfold LevelRealized
  rw [eu,ev]
  obtain ⟨L,hc,he,hr⟩:=hh
  refine ⟨L,hc,?_,?_⟩
  · intro i y
    simpa only [onCell,PrefixCell.into,OccMemory.residue,S',T',Matrix.conjTranspose_mul,Matrix.mul_assoc] using he i y
  · intro x y n j
    simpa only [onCell,PrefixCell.into,OccMemory.residue,S',T',Matrix.conjTranspose_mul,Matrix.mul_assoc] using hr x y n j

def volume (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) : ℕ := (∑x,(S x).dim)+(∑y,(T y).dim)

theorem drops_on_peak (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (h:ℝ) (C:PeakFrames S p h) (B:PeakFrames T q h)
    (att:(∃ (x : X) (hx:0<(S x).dim),jointPeak S p x hx=h) ∨ ∃ (y : Y) (hy:0<(T y).dim),jointPeak T q y hy=h) :
    volume (fun x=>(S x).residue (C x)) (fun y=>(T y).residue (B y))<volume S T := by
  have le₁:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>(C x).le)
  have le₂:=Finset.sum_le_sum (s:=Finset.univ) (fun y _=>(B y).le)
  rcases att with ⟨x,hx,e⟩|⟨y,hy,e⟩
  · have lt₁:=Finset.sum_lt_sum (s:=Finset.univ) (fun x _=>(C x).le)
      ⟨x,Finset.mem_univ _,(C x).lt ((peak_iff_score S p hp h x hx).mpr e)⟩
    change (∑x,(C x).m)+(∑y,(B y).m)<(∑x,(S x).dim)+(∑y,(T y).dim)
    omega
  · have lt₂:=Finset.sum_lt_sum (s:=Finset.univ) (fun y _=>(B y).le)
      ⟨y,Finset.mem_univ _,(B y).lt ((peak_iff_score T q hq h y hy).mpr e)⟩
    change (∑x,(C x).m)+(∑y,(B y).m)<(∑x,(S x).dim)+(∑y,(T y).dim)
    omega

end Release007.Harmonic
