import Release007.InductionRareMargins

/-! Two *separate* margins. Local rare-vs-rare comparison only needs a
positive margin, whereas the winning rare column can be placed above any
prescribed absolute bulk exponent. This avoids any need to closely match
quantum tropical rates by an initial classical measurement. -/
noncomputable section
namespace Release007.Graded.RareAtlas
open Set Metric Induction
open scoped BigOperators InnerProductSpace Pointwise
set_option maxHeartbeats 900000
attribute [local instance] Classical.propDecidable
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)
abbrev allSrc (z:Z (V:=V)):=Σj:R.J,R.Src j z
abbrev allTgt (z:Z (V:=V)):=Σj:R.J,R.Tgt j z

def rate (L:ℝ) (j:R.J) (i:I):ℝ:=Real.exp (L*(R.atlas.shift j) i)
def shiftedSource (L:ℝ) (z:Z (V:=V)):Table I (R.allSrc z):=fun i u=>
  R.rate L u.1 i*R.srcRows u.1 z i u.2
def shiftedTarget (L:ℝ) (z:Z (V:=V)):Table I (R.allTgt z):=fun i u=>
  R.rate L u.1 i*R.tgtRows u.1 z i u.2
theorem source_shift_pos (hp:Positive P) (L:ℝ) (z:Z (V:=V)):Positive (R.shiftedSource L z):=
  fun i u=>mul_pos (Real.exp_pos _) (R.src_pos hp _ _ _ _)
theorem target_shift_pos (hq:Positive Q) (L:ℝ) (z:Z (V:=V)):Positive (R.shiftedTarget L z):=
  fun i u=>mul_pos (Real.exp_pos _) (R.tgt_pos hq _ _ _ _)

theorem row_shift_score {T:Type*} (p:Table I T) (hp:Positive p) (v x:E (I:=I)) (L:ℝ) (u:T):
    score (coords x) (fun i k=>Real.exp (L*v i)*p i k) u=L*⟪x,v⟫_ℝ+score (coords x) p u:=by
  simp only [score,Real.log_mul (Real.exp_pos _).ne' (hp _ _).ne',Real.log_exp,mul_add,Finset.sum_add_distrib]
  congr 1;rw [PiLp.inner_apply,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  change x i*(L*v i)=L*(v i*x i);ring

theorem shift_s (hp:Positive P) (j:R.J) (z:Z (V:=V)) (L:ℝ) (x:E (I:=I)) (u:R.Src j z):
    score (coords x) (R.shiftedSource L z) ⟨j,u⟩=L*⟪x,R.atlas.shift j⟫_ℝ+score (coords x) (R.srcRows j z) u:=
  row_shift_score (R.srcRows j z) (R.src_pos hp j z) _ x L u
theorem shift_t (hq:Positive Q) (j:R.J) (z:Z (V:=V)) (L:ℝ) (x:E (I:=I)) (u:R.Tgt j z):
    score (coords x) (R.shiftedTarget L z) ⟨j,u⟩=L*⟪x,R.atlas.shift j⟫_ℝ+score (coords x) (R.tgtRows j z) u:=
  row_shift_score (R.tgtRows j z) (R.tgt_pos hq j z) _ x L u

theorem two_margins (hp:Positive P) (hq:Positive Q) (M:ℝ):
    ∃L:ℝ,0<L ∧ ∃g:ℝ,0<g ∧ ∀x∈exterior I,∀z:Z (V:=V),∃u:R.allSrc z,
      M<score (coords x) (R.shiftedSource L z) u ∧
      ∀y:R.allTgt z,g+score (coords x) (R.shiftedTarget L z) y≤score (coords x) (R.shiftedSource L z) u:=by
  classical
  obtain ⟨γ,hγ,sep⟩:=R.atlas.separators
  obtain ⟨C,hC,bd⟩:=R.raw_bounds
  obtain ⟨e,he,localGap⟩:=R.inside_margin hp
  let L:=max (C+|M|+1) ((2*C+1)/γ)+1
  have L₁:C+|M|+1≤L:=by unfold L;linarith [le_max_left (C+|M|+1) ((2*C+1)/γ)]
  have L₂:(2*C+1)/γ≤L:=by unfold L;linarith [le_max_right (C+|M|+1) ((2*C+1)/γ)]
  have pos:0<L:=by linarith [abs_nonneg M]
  have big:2*C+1≤L*γ:=(div_le_iff₀ hγ).1 L₂
  refine ⟨L,pos,min 1 e,lt_min zero_lt_one he,?_⟩
  intro x hx z
  obtain ⟨⟨j,hj,hj'⟩,hh⟩:=sep x hx
  let v:=Classical.choice (R.src_inhab j z)
  have nj: (Finset.univ:Finset (R.allSrc z)).Nonempty:=⟨⟨j,v⟩,Finset.mem_univ _⟩
  obtain ⟨top,_,htop⟩:=Finset.univ.exists_max_image (score (coords x) (R.shiftedSource L z)) nj
  have maximal(u:R.allSrc z):score (coords x) (R.shiftedSource L z) u≤score (coords x) (R.shiftedSource L z) top:=htop u (Finset.mem_univ u)
  have cover:=maximal ⟨j,v⟩
  rw [R.shift_s hp] at cover
  have hcover:=mul_lt_mul_of_pos_left hj' pos
  have vlow:-C≤score (coords x) (R.srcRows j z) v:= (bd x hx).1 j z v
  refine ⟨top,?_,?_⟩
  · nlinarith only [cover,hcover,vlow,L₁,big,hC,le_abs_self M]
  · rintro ⟨k,y⟩
    rw [R.shift_t hq]
    by_cases hk:x∈closedBall (R.atlas.center k).1 (2*R.atlas.radius k)
    · obtain ⟨u,gu⟩:=localGap k x hx hk z y
      have mu:=maximal ⟨k,u⟩
      rw [R.shift_s hp] at mu
      linarith only [min_le_right 1 e,gu,mu]
    · have bad:=hh k (lt_of_not_ge (fun h=>hk (mem_closedBall.mpr h)))
      have hbad:=mul_lt_mul_of_pos_left bad pos
      have yhi:=(bd x hx).2 k z y
      nlinarith only [min_le_left 1 e,cover,hcover,vlow,hbad,yhi,big,hC]

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.two_margins