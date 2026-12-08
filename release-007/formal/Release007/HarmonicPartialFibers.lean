import Release007.InductionPartial
import Release007.HarmonicGradeRestriction
/-! # Glue partial classical converters on a description-independent finite family of top fibers -/
noncomputable section
open scoped BigOperators
namespace Release007.Harmonic
variable {I X Y A:Type} [Fintype X] [Fintype Y] [DecidableEq A]

def baseAt (p:Table I X) (g:X→A) (t:A) : Table I (GradeFiber g t) := fun i z=>p i z.val
def extendFiber (g:X→A) (k:Y→A) (t:A) (K:GradeFiber g t→GradeFiber k t→ℝ) (x:X) (y:Y) : ℝ :=
  if e:g x=t ∧ k y=t then K ⟨x,e.1⟩ ⟨y,e.2⟩ else 0

theorem extend_nonneg (g:X→A) (k:Y→A) (t:A) (K:GradeFiber g t→GradeFiber k t→ℝ)
    (hc:Substochastic K) (x y) : 0≤extendFiber g k t K x y := by
  unfold extendFiber;split <;> first | apply hc.1 | exact le_rfl

theorem extend_cap (g:X→A) (k:Y→A) (t:A) (K:GradeFiber g t→GradeFiber k t→ℝ)
    (hc:Substochastic K) (x:X) : ∑y,extendFiber g k t K x y≤1 := by
  by_cases hx:g x=t
  · rw [←sum_supported_subtype (fun y=>k y=t) (extendFiber g k t K x) (fun y hy=>dif_neg (fun e=>hy e.2))]
    have eq:(∑y:GradeFiber k t,extendFiber g k t K x y.val)=∑y:GradeFiber k t,K ⟨x,hx⟩ y:=
      Finset.sum_congr rfl (fun y _=>dif_pos ⟨hx,y.property⟩)
    exact eq.le.trans (hc.2 ⟨x,hx⟩)
  · have e:∀y,extendFiber g k t K x y=0:=fun y=>dif_neg (fun h=>hx h.1)
    simp [e]

theorem extend_rows (p:Table I X) (q:Table I Y) (g:X→A) (k:Y→A) (t:A)
    (K:GradeFiber g t→GradeFiber k t→ℝ) (he:Converts (baseAt p g t) (baseAt q k t) K)
    (i:I) (y:Y) (hy:k y=t) : ∑x,p i x*extendFiber g k t K x y=q i y := by
  rw [←sum_supported_subtype (fun x=>g x=t) (fun x=>p i x*extendFiber g k t K x y)
    (fun x hx=>by dsimp only;rw [show extendFiber g k t K x y=0 from dif_neg (fun e=>hx e.1),mul_zero])]
  have eq:(∑x:GradeFiber g t,p i x.val*extendFiber g k t K x.val y)=∑x:GradeFiber g t,p i x.val*K x ⟨y,hy⟩:=
    Finset.sum_congr rfl fun x _=>congrArg (p i x.val*·) (dif_pos ⟨x.property,hy⟩)
  exact eq.trans (he i ⟨y,hy⟩)

structure FiberPartial (p:Table I X) (q:Table I Y) (g:X→A) (k:Y→A) (sel:A→Prop) where
  K:X→Y→ℝ
  budget:Substochastic K
  agrees:∀x y,K x y≠0→g x=k y
  valid_inputs:∀x y,K x y≠0→sel (g x)
  filled:∀i y,sel (k y)→(∑x,p i x*K x y)=q i y

theorem fiber_partial_exists (p:Table I X) (q:Table I Y) (g:X→A) (k:Y→A) (sel:A→Prop)
    (hr:∀t,sel t→∃K,Substochastic K ∧ Converts (baseAt p g t) (baseAt q k t) K) :
    Nonempty (FiberPartial p q g k sel) := by
  classical
  let F:=fun t (ht:sel t)=>(hr t ht).choose
  have hi t (ht:sel t) : Substochastic (F t ht):=(hr t ht).choose_spec.1
  have se t (ht:sel t) : Converts (baseAt p g t) (baseAt q k t) (F t ht):=(hr t ht).choose_spec.2
  let L (x:X) (y:Y) := if ht:sel (g x) then extendFiber g k (g x) (F (g x) ht) x y else 0
  have agree x y (h:L x y≠0):g x=k y:=by
    by_contra he
    by_cases hs:sel (g x) <;> simp [L,hs,extendFiber,Ne.symm he] at h
  refine ⟨⟨L,⟨?_,?_⟩,agree,?_,?_⟩⟩
  · intro x y
    by_cases hs:sel (g x)
    · simpa only [L,dif_pos hs] using extend_nonneg g k (g x) _ (hi _ hs) x y
    · simp [L,hs]
  · intro x
    by_cases hs:sel (g x)
    · simpa only [L,dif_pos hs] using extend_cap g k (g x) _ (hi _ hs) x
    · simp [L,hs]
  · intro x y hh;by_contra hn;exact hh (dif_neg hn)
  · intro i y hy
    have e (x):L x y=extendFiber g k (k y) (F (k y) hy) x y := by
      by_cases hx:g x=k y
      · have hg:sel (g x):=hx ▸ hy
        rw [show L x y=extendFiber g k (g x) (F (g x) hg) x y from dif_pos hg]
        have cong (s t:A) (e:s=t) (hs:sel s) (ht:sel t) : extendFiber g k s (F s hs) x y=extendFiber g k t (F t ht) x y:=by subst t;rfl
        exact cong _ _ hx hg hy
      · have hl:L x y=0:=not_ne_iff.mp (fun h=>hx (agree x y h))
        rw [hl];symm;unfold extendFiber;exact dif_neg (fun h=>hx h.1)
    simp_rw [e]
    exact extend_rows p q g k (k y) _ (se _ hy) i y rfl

theorem FiberPartial.target_zero {p:Table I X} {q:Table I Y} {g:X→A} {k:Y→A} {sel:A→Prop}
    (D:FiberPartial p q g k sel) (y:Y) (hy:¬sel (k y)) (x:X) : D.K x y=0 :=
  not_ne_iff.mp (fun hn=>hy ((D.agrees x y hn) ▸ D.valid_inputs x y hn))

end Release007.Harmonic
