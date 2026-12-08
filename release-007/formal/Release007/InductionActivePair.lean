import Release007.InductionSecondaryBank
/-! The complete active signed likelihood law contains every ordered pair
in the active family, even when its anchor is neither member.  Projection
tilts by the *actual* reanchoring weight rather than just forgetting entries. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 650000
variable {I J X Y G V T:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable [AddCommGroup V] [AddCommGroup T]
def evalHom (i:J):(J→ℝ)→+ℝ where
  toFun v:=v i
  map_zero':=rfl
  map_add' _ _:=rfl

theorem charProj_single (φ:V→+T) (δ:V→+ℝ) (v:V) (s:ℝ):
    charProj φ δ (AddMonoidAlgebra.single v s)=AddMonoidAlgebra.single (φ v) (Real.exp (δ v)*s) := by
  rw [charProj,AddMonoidAlgebra.lift_single]
  change s • Finsupp.single _ (Real.exp _)=Finsupp.single _ _
  rw [Finsupp.smul_single,smul_eq_mul,mul_comm];rfl

theorem charProj_gradeAtoms (φ:V→+T) (δ:V→+ℝ) (a:X→G) (u:X→V) (w:X→ℝ) (t:G):
    charProj φ δ (gradeAtoms a u w t)=gradeAtoms a (φ ∘ u) (fun x=>Real.exp (δ (u x))*w x) t := by
  classical
  simp only [gradeAtoms,gradePoly_coeff,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h:a x=t <;> simp only [h,if_true,if_false,map_zero,charProj_single,Function.comp_apply]

theorem pair_projection_coeff (P:Table I X) (hp:Positive P) (a:X→G) (sel:J→I) (i j e:J) (t:G):
    charProj (evalHom i-evalHom j) (evalHom j) (likelihoodPoly (fun k=>P (sel k)) a e t)=
       pairPhys P a (sel i) (sel j) t := by
  change charProj _ _ (gradeAtoms a _ _ t)=_
  rw [charProj_gradeAtoms]
  unfold pairPhys
  congr 2
  · funext x
    change Real.log (P (sel i) x/P (sel e) x)-Real.log (P (sel j) x/P (sel e) x)=Real.log (P (sel i) x/P (sel j) x)
    simp only [Real.log_div (hp _ _).ne' (hp _ _).ne'];ring
  · funext x
    change Real.exp (Real.log (P (sel j) x/P (sel e) x))*P (sel e) x=P (sel j) x
    rw [Real.exp_log (div_pos (hp _ _) (hp _ _)),div_mul_cancel₀ _ (hp _ _).ne']

theorem pair_support_active (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a:X→G) (b:Y→G) (sel:J→I) (i j e:J):
    (pairDef P Q a b (sel i) (sel j)).support ⊆
        (likelihoodPoly (fun k=>P (sel k)) a e-likelihoodPoly (fun k=>Q (sel k)) b e).support := by
  classical
  intro t h
  contrapose! h
  rw [Finsupp.notMem_support_iff] at h ⊢
  change likelihoodPoly _ a e t-likelihoodPoly _ b e t=0 at h
  change pairPhys P a (sel i) (sel j) t-pairPhys Q b (sel i) (sel j) t=0
  have he:=congrArg (charProj (evalHom i-evalHom j) (evalHom j)) h
  simpa only [map_sub,map_zero,pair_projection_coeff P hp a sel i j e t,pair_projection_coeff Q hq b sel i j e t] using he

end Release007.Graded
#print axioms Release007.Graded.pair_support_active