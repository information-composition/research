import Release007.AnalyticFlagAssembly
import Release007.AnalyticProtectedMesh
import Release007.AnalyticSimultaneous
/-! # Turning a common protected grid into actual flag rows with exact outer tails -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary

theorem grid_majorizes {S : Finset ℝ} {f g : ℝ→ℝ} (hf : ConvexOn ℝ univ f)
    (hg : GeneratedOn (S:Set ℝ) g) (fit : ∀x∈S,g x=f x) {L U x:ℝ}
    (hL:L∈S) (hU:U∈S) (hx:x∈Icc L U) : f x≤g x := by
  classical
  by_cases h:x∈S
  · exact (fit x h).ge
  obtain ⟨a,ha,b,hb,hax,hxb,hgap⟩:=adjacent_bracket S hL hU hx h
  have hab:=hax.trans hxb
  have hx' : x∈Icc a b:=⟨hax.le,hxb.le⟩
  obtain ⟨c,d,aff⟩:=hg.affineOn_gap a b hgap
  calc
    f x≤secant f a b x:=convex_below_secant hf (mem_univ _) (mem_univ _) hab hx'
    _=secant g a b x:=by simp [secant,fit a ha,fit b hb]
    _=g x:=secant_eq_affine hab hx' aff

theorem grid_exact_affine {S:Finset ℝ} {f g:ℝ→ℝ} (hg:GeneratedOn (S:Set ℝ) g)
    (fit:∀x∈S,g x=f x) {L U x c d:ℝ} (hL:L∈S) (hU:U∈S) (hx:x∈Icc L U)
    (aff : ∀y∈Icc L U,f y=c+d*y) : g x=f x := by
  classical
  by_cases h:x∈S
  · exact fit x h
  obtain ⟨a,ha,b,hb,hax,hxb,hgap⟩:=adjacent_bracket S hL hU hx h
  have hab:=hax.trans hxb
  have hx' : x∈Icc a b:=⟨hax.le,hxb.le⟩
  have hla : L≤a:= (hgap L hL).resolve_right (not_le.2 (hx.1.trans_lt hxb))
  have hbu : b≤U := (hgap U hU).resolve_left (not_le.2 (hax.trans_le hx.2))
  obtain ⟨u,v,ag⟩:=hg.affineOn_gap a b hgap
  calc
    _=secant g a b x := (secant_eq_affine hab hx' ag).symm
    _=secant f a b x := by simp [secant,fit a ha,fit b hb]
    _=f x := secant_eq_affine hab hx' (fun y hy=>aff _ ⟨hla.trans hy.1,hy.2.trans hbu⟩)

/-- g only needs to be supplied by its common grid; it is not assumed to have
the physical outer slopes. Those are restored exactly without ever disturbing
any comparison argument in [L,U]. -/
theorem grid_rows_with_tails {S:Finset ℝ} (f g:ℝ→ℝ) (hf:ConvexOn ℝ univ f)
    (hg:GeneratedOn (S:Set ℝ) g) (fit:∀x∈S,g x=f x) {L l u U h₁ h₂:ℝ}
    (hL:0<L) (hLl:L≤l) (hlu:l<u) (huU:u≤U)
    (kL:L∈S) (kl:l∈S) (ku:u∈S) (kU:U∈S)
    (left:∀x≤l,f x=h₁-x*h₂) (right:∀x≥u,f x=0) :
    ∃(n:ℕ)(p q:Fin n→ℝ),(∀i,0<p i) ∧ (∀i,0<q i) ∧ (∑i,p i)=h₁ ∧ (∑i,q i)=h₂ ∧
      (∀x>0,x≤l→plusTest p q x=h₁-x*h₂) ∧ (∀x>0,u≤x→plusTest p q x=0) ∧
      (∀x>0,x∈Icc L U→plusTest p q x=g x) := by
  classical
  let R : Fin 3→BandRegion:=![.left L,.middle L U,.right U]
  let P : Fin 3→ℝ→ℝ:=![fun x=>h₁-x*h₂,g,fun _=>0]
  let X (x:ℝ):=if x≤L then h₁-x*h₂ else if U≤x then 0 else g x
  have hLU : L<U:=hLl.trans_lt (hlu.trans_le huU)
  have leq : g L=h₁-L*h₂ := (fit L kL).trans (left _ hLl)
  have ueq : g U=0 := (fit U kU).trans (right _ huU)
  have patch (j:Fin 3) (x:ℝ) (hx:x∈(R j).carrier) : P j x=X x := by
    fin_cases j
    · change x≤L at hx; simp [P,X,hx]
    · change x∈Icc L U at hx
      change g x=_
      by_cases c:x≤L
      · have e:=le_antisymm c hx.1;subst x;simp [X,leq]
      · by_cases d:U≤x
        · have e:=le_antisymm hx.2 d;subst x;simp [X,c,ueq]
        · simp [X,c,d]
    · change U≤x at hx;have e:¬x≤L:=not_le.2 (hLU.trans_le hx);simp [P,X,e,hx]
  obtain ⟨n,p,q,hp,hq,mp,mq,values⟩:=assemble_flag_rows R P f
    (by intro j;fin_cases j <;> simp [R,BandRegion.ordered,hLU.le])
    (by intro x;by_cases h:x≤L;exact ⟨0,h⟩;by_cases h':U≤x;exact ⟨2,h'⟩;exact ⟨1,le_of_not_ge h,le_of_not_ge h'⟩)
    (fun i j x hi hj=>(patch i x hi).trans (patch j x hj).symm)
    hf
    (by intro j;fin_cases j
        · simpa [P,sub_eq_add_neg,mul_comm] using affine_convex h₁ (-h₂)
        · exact hg.forget.convex
        · exact convexOn_const _ convex_univ)
    (by intro j x hx;fin_cases j
        · exact (left x (le_trans hx hLl)).le
        · exact grid_majorizes hf hg fit kL kU hx
        · exact (right x (le_trans huU hx)).le)
    (by intro j x hx;fin_cases j
        · have e : x=L:=by simpa [R,BandRegion.ends] using hx
          subst x;exact (left L hLl).symm
        · have e : x=L ∨ x=U:=by simpa [R,BandRegion.ends] using hx
          rcases e with rfl|rfl;exact fit _ kL;exact fit _ kU
        · have e : x=U:=by simpa [R,BandRegion.ends] using hx
          subst x;exact (right U huU).symm)
    (by intro j;fin_cases j
        · exact ⟨∅,fun a b _ _=>⟨h₁,-h₂,fun x _=>by dsimp [P];ring⟩⟩
        · exact ⟨S,fun a b _ h=>hg.affineOn_gap a b h⟩
        · exact ⟨∅,fun a b _ _=>⟨0,0,fun x _=>by simp [P]⟩⟩)
    (L:=L) (U:=U) hL (fun x _ hx=>⟨0,hx.le,rfl⟩) (fun x hx=>⟨2,hx,rfl⟩)
  refine ⟨n,p,q,hp,hq,mp,mq,?_,?_,fun x hx h=>values 1 x hx h⟩
  · intro x hx hxl
    by_cases c:x≤L
    · exact values 0 x hx c
    · have h : x∈Icc L l:=⟨le_of_not_ge c,hxl⟩
      have e := grid_exact_affine hg fit kL kl h (c:=h₁) (d:=-h₂) (fun y hy=>by rw [left y hy.2];ring)
      exact (values 1 x hx ⟨h.1,hxl.trans (hlu.le.trans huU)⟩).trans (e.trans (left x hxl))
  · intro x hx hux
    by_cases c:U≤x
    · exact values 2 x hx c
    · have h:x∈Icc u U:=⟨hux,le_of_not_ge c⟩
      have e := grid_exact_affine hg fit ku kU h (c:=0) (d:=0) (fun y hy=>by simp [right y hy.1])
      exact (values 1 x hx ⟨hLl.trans (hlu.le.trans hux),h.2⟩).trans (e.trans (right x hux))

#print axioms grid_rows_with_tails
end Release007.Analytic.Binary