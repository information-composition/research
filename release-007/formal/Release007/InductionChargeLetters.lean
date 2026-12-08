import Release007.InductionNeutralFrames

/-! Delete precisely the zero-dimensional spectral letters. The remaining
finite list resolves each entire flag and preserves every old row trace.
For any fixed old Kraus arrow and fixed output letter at most one input
letter can contribute; this is what allows arbitrary spectator matrices. -/
noncomputable section
namespace Release007.Induction.Neutral
open Matrix Oblique Quadratic
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 600000
variable {C:Type*} [Fintype C] [DecidableEq C] {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]
  {A B:(c:C)→Operator (D c)} {F:Family A B} {L:F.Cover} {ha:∀c,(A c).PosDef} {hb:∀c,(B c).PosDef}

namespace Family.Display
variable (G:Family.Display F L ha hb)
abbrev Atom (c:C):=Σb:L.idx,{x:ℝ//x∈(F.spec L ha hb b c).supp}
abbrev Letter (c:C):={u:Atom (F:=F) (L:=L) (ha:=ha) (hb:=hb) c // 0<G.size u.1 c u.2.1}
def charge {c:C} (x:G.Letter c):ℝ:=x.1.2.1
def key {c:C} (x:G.Letter c):L.idx:=x.1.1
def dimension {c:C} (x:G.Letter c):ℕ:=G.size (G.key x) c (G.charge x)
def U {c:C} (x:G.Letter c) : Matrix (D c) (Fin (G.dimension x)) ℂ:=G.whole (G.key x) c (G.charge x)
theorem dimension_pos {c:C} (x:G.Letter c):0<G.dimension x:=x.2
theorem U_iso {c:C} (x:G.Letter c):(G.U x)ᴴ*G.U x=1:=G.whole_iso ..
theorem U_ratio {c:C} (x:G.Letter c):(G.U x)ᴴ*A c*G.U x=(Real.exp (G.charge x):ℂ) • ((G.U x)ᴴ*B c*G.U x):=G.whole_ratio ..

private theorem atom_zero (c:C) (u:Atom (F:=F) (L:=L) (ha:=ha) (hb:=hb) c) (h:¬0<G.size u.1 c u.2.1) :
    G.whole u.1 c u.2.1*(G.whole u.1 c u.2.1)ᴴ=0 := by
  haveI:IsEmpty (Fin (G.size u.1 c u.2.1)):=⟨fun i=>h (Nat.zero_lt_of_lt i.isLt)⟩
  ext i j
  simp only [Matrix.mul_apply,Finset.univ_eq_empty,Finset.sum_empty,Matrix.zero_apply]

theorem U_resolve (c:C):(∑x:G.Letter c,G.U x*(G.U x)ᴴ)=1 := by
  classical
  let T:=Atom (F:=F) (L:=L) (ha:=ha) (hb:=hb) c
  let f:=fun u:T=>G.whole u.1 c u.2.1*(G.whole u.1 c u.2.1)ᴴ
  let p:=fun u:T=>0<G.size u.1 c u.2.1
  change (∑x:{u:T//p u},f x.1)=1
  have hh:=Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset T)) f (p:=p)
  calc _=∑u:T,if p u then f u else 0 := by simpa only [Finset.sum_filter,Finset.subtype_univ] using hh
       _=∑u:T,f u := Finset.sum_congr rfl fun u _=>by by_cases h:p u <;> simp [h, show ¬p u→f u=0 from G.atom_zero c u]
       _=1 := by
         rw [Fintype.sum_sigma]
         rw [←G.whole_resolve c]
         apply Finset.sum_congr rfl
         intro b _
         exact Finset.sum_coe_sort (F.spec L ha hb b c).supp (fun x:ℝ=>G.whole b c x*(G.whole b c x)ᴴ)

theorem traces (H:(c:C)→Operator (D c)) (c:C) :
    (∑x:G.Letter c,((G.U x)ᴴ*H c*G.U x).trace.re)=(H c).trace.re := by
  calc _=∑x:G.Letter c,(G.U x*(G.U x)ᴴ*H c).trace.re := Finset.sum_congr rfl (fun x _=>congrArg Complex.re (Matrix.trace_mul_cycle _ _ _))
       _=((∑x:G.Letter c,G.U x*(G.U x)ᴴ)*H c).trace.re := by simp only [Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
       _=_ := by rw [G.U_resolve,Matrix.one_mul]

def code (e:F.Edge) (x:G.Letter (F.source e)) (y:G.Letter (F.target e)) :=
  (G.U y)ᴴ*F.edge e*G.U x

theorem code_grade (e:F.Edge) (x:G.Letter (F.source e)) (y:G.Letter (F.target e)) (h:G.code e x y≠0) :
    G.key y=G.key x ∧ G.charge y=G.charge x+F.shift e := by
  have he:G.key y=G.key x:=by by_contra hn; exact h (G.whole_wrong_component e (G.key x) (G.key y) hn _ _)
  refine ⟨he,?_⟩
  by_contra hn
  apply h
  rcases x with ⟨⟨k,⟨a,ha'⟩⟩,hx⟩
  rcases y with ⟨⟨k',⟨b,hb'⟩⟩,hy⟩
  change k'=k at he
  subst k'
  exact G.whole_wrong_grade e k hn

theorem unique_input (e:F.Edge) (y:G.Letter (F.target e)) (x x':G.Letter (F.source e))
    (h:G.code e x y≠0) (h':G.code e x' y≠0) : x=x' := by
  obtain ⟨hb,hs⟩:=G.code_grade e x y h
  obtain ⟨hb',hs'⟩:=G.code_grade e x' y h'
  have eb:G.key x=G.key x':=hb.symm.trans hb'
  have es:G.charge x=G.charge x':=add_right_cancel (hs.symm.trans hs')
  rcases x with ⟨⟨k,⟨l,hl⟩⟩,hx⟩
  rcases x' with ⟨⟨k',⟨l',hl'⟩⟩,hx'⟩
  change k=k' at eb
  change l=l' at es
  subst k'; subst l'; rfl
end Family.Display
end Release007.Induction.Neutral
#print axioms Release007.Induction.Neutral.Family.Display.traces
#print axioms Release007.Induction.Neutral.Family.Display.unique_input