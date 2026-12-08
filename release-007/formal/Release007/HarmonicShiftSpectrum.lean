import Release007.HarmonicLowerState
import Release007.HarmonicExternalSlices
/-! # The exact new signed height law is the weighted translation of all old laws, (37) -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I G E X Y F S F₀:Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup E] [DecidableEq E]
  [Fintype X] [Fintype Y] [Fintype F] [Fintype F₀] [Fintype S]

def heightPoly (a:X→Aug G E) (b:Y→Aug G E) (v:X→ℝ) (w:Y→ℝ) (g:F→Aug G E) (d:F→ℝ) :
    AddMonoidAlgebra ℝ (G×ℝ) :=
  (Induction.gradePoly (fun x=>(a x).1) v-Induction.gradePoly (fun y=>(b y).1) w)*
    Induction.gradePoly (fun f=>(g f).1) d

def heightMap : Aug G E→+G×ℝ:=AddMonoidHom.fst _ _
def externalMap : Aug G E→+G:=(AddMonoidHom.fst G ℝ).comp heightMap

theorem project_gradePoly (φ:E→+G) (s:F→E) (w:F→ℝ) :
    Graded.charProj φ 0 (Induction.gradePoly s w)=Induction.gradePoly (φ ∘ s) w := by
  rw [Graded.charProj_gradePoly];simp only [AddMonoidHom.zero_apply,Real.exp_zero,one_mul]

theorem height_convolved (a:X→Aug G E) (b:Y→Aug G E) (v:X→ℝ) (w:Y→ℝ)
    (g₀:F₀→Aug G E) (d₀:F₀→ℝ) (g:F→Aug G E) (d:F→ℝ) (s:S→Aug G E) (u:S→ℝ)
    (he:Induction.gradePoly g d=Induction.gradePoly g₀ d₀*Induction.gradePoly s u) :
    heightPoly a b v w g d=heightPoly a b v w g₀ d₀ * Induction.gradePoly (fun k=>(s k).1) u := by
  have e:=congrArg (Graded.charProj (heightMap (G:=G) (E:=E)) 0) he
  simp only [map_mul,project_gradePoly] at e
  unfold heightPoly
  exact (congrArg (_*·) e).trans (mul_assoc _ _ _).symm

theorem height_shift_spectrum (a:X→Aug G E) (b:Y→Aug G E) (v:X→ℝ) (w:Y→ℝ)
    (g₀:F₀→Aug G E) (d₀:F₀→ℝ) (g:F→Aug G E) (d:F→ℝ) (s:S→Aug G E) (u:S→ℝ)
    (he:Induction.gradePoly g d=Induction.gradePoly g₀ d₀*Induction.gradePoly s u) (T:G) :
    (fun h=>heightPoly a b v w g d (T,h))=
    Induction.heightMix (fun r h=>heightPoly a b v w g₀ d₀ (T-(s r).1.1,h)) (fun r=>(s r).1.2) u := by
  rw [height_convolved a b v w g₀ d₀ g d s u he]
  exact Induction.heightMix_product _ (fun r=>(s r).1.1) _ _ T

theorem heightPoly_sector_gap (a:X→Aug G E) (b:Y→Aug G E) (p:Table I X) (q:Table I Y)
    (g:F→Aug G E) (D:Table I F) (anchor:I) (T:G) (h:ℝ) :
    heightPoly a b (p anchor) (q anchor) g (D anchor) (T,h)=
    (∑z:ExternalOcc a g T,if (hcTotal a g T z).1=h then Graded.sectorTable p (extGrade ∘ a) (extGrade ∘ g) D T anchor z else 0)-
    (∑z:ExternalOcc b g T,if (hcTotal b g T z).1=h then Graded.sectorTable q (extGrade ∘ b) (extGrade ∘ g) D T anchor z else 0) := by
  rw [external_height_mass,external_height_mass,heightPoly,sub_mul]
  rfl

theorem external_support_sum (g₀:F₀→Aug G E) (g:F→Aug G E) (B:Finset (Aug G E))
    (h:Graded.flagSupport g=Graded.flagSupport g₀+B) :
    Graded.flagSupport (extGrade ∘ g)=Graded.flagSupport (extGrade ∘ g₀)+B.image extGrade := by
  rw [Graded.flagSupport_comp,h,Graded.flagSupport_comp]
  exact Graded.image_minkowski _ _ (externalMap (G:=G) (E:=E))

end Release007.Harmonic
