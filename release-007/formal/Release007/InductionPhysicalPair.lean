import Release007.InductionChargeFibers
import Release007.InductionEmbedding

/-! Construct the whole neutral diagram from the paper's actual selected
Cartesian sectors and factorwise equality of the physical likelihood atoms.
The positivity and TP required by the raw neutral construction are derived,
not new hypotheses. All of the other rows remain present in every sector. -/
noncomputable section
namespace Release007.Graded
open Matrix Induction Induction.Neutral Induction.Quadratic
open scoped BigOperators MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
variable {I X Y G:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

def pairAug (a:X→G) (P:Table I X) (i j:I) (x:X):G×ℝ:=(a x,logRatio (P i) (P j) x)
def AtomsNeutral (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (i j:I) (t:G) : Prop :=
  ∀c,∀v:ℝ,fiberMass (fun x:{x:X//a x=t-H.grade c}=>P i x.1) (fun x=>logRatio (P i) (P j) x.1) v =
    fiberMass (fun y:{y:Y//b y=t-H.grade c}=>Q i y.1) (fun y=>logRatio (Q i) (Q j) y.1) v

structure NeutralEvidence (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (i j:I) (U:Set G) where
  bound:{t:G//t∈U}→ℕ
  K:(g:{t:G//t∈U})→HKraus H (fun z:Occ a H.grade g.1=>z.1.2) (fun w:Occ b H.grade g.1=>w.1.2) (bound g)
  tni:∀g,HTNI H _ _ (K g)
  maps:∀g,HReturn H _ _ (fun h z=>P h z.1.1) (fun h w=>Q h w.1.1) (K g)
  atoms:∀g:{t:G//t∈U},AtomsNeutral P Q a b H i j g.1
  hp:Positive P
  hq:Positive Q

def evidence_of_sectors (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (i j:I) (U:Set G)
    (hp:Positive P) (hq:Positive Q) (hs:∀t∈U,quantumSector P Q a b H t)
    (hn:∀t∈U,AtomsNeutral P Q a b H i j t) : NeutralEvidence P Q a b H i j U := by
  classical
  choose r K hc he using (fun g:{t:G//t∈U}=>hs g.1 g.2)
  exact ⟨r,K,hc,he,fun g=>hn g.1 g.2,hp,hq⟩

namespace NeutralEvidence
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {i j:I} {U:Set G}
variable (E:NeutralEvidence P Q a b H i j U)

theorem raw_maps (g:{t:G//t∈U}) (h:I) (w:Occ b H.grade g.1) :
    mapped (E.K g) (scaled (fun z:Occ a H.grade g.1=>z.1.2) (H.block h) (fun z=>P h z.1.1)) w=
      scaled (fun w:Occ b H.grade g.1=>w.1.2) (H.block h) (fun w=>Q h w.1.1) w := by
  simpa only [scaled,mapped,Matrix.mul_smul,Matrix.smul_mul] using E.maps g h w

def diagram : Family (H.block i) (H.block j) where
  Sector:={t:G//t∈U}
  Z g:=Occ a H.grade g.1
  W g:=Occ b H.grade g.1
  V g:=Fin (E.bound g)
  src _ z:=z.1.2
  dst _ w:=w.1.2
  p _ z:=P i z.1.1
  q _ z:=P j z.1.1
  r _ w:=Q i w.1.1
  u' _ w:=Q j w.1.1
  p_pos _ z:=E.hp i z.1.1
  q_pos _ z:=E.hp j z.1.1
  r_pos _ w:=E.hq i w.1.1
  u_pos _ w:=E.hq j w.1.1
  K:=E.K
  tp g:=by
    have h:=physical_neutral_tests P Q a b H i j g.1 (E.atoms g) (fun c _=>traceTable H i c)
    exact tp_of_heterogeneous_row_tight H _ _ _ _ (E.K g) (E.tni g) (E.maps g) i (fun z=>E.hp i z.1.1)
      (by simpa only [mul_comm] using h)
  mapA g:=E.raw_maps g i
  mapB g:=E.raw_maps g j
  neutral g:=physical_neutral_tests P Q a b H i j g.1 (E.atoms g)

def cover : E.diagram.Cover := by
  classical
  have hpos:=Release007.Graded.traceTable_pos H
  have hx:∃c:Fin H.count,0<traceTable H i c := by
    by_contra he
    have hz:∀c:Fin H.count,traceTable H i c=0 := fun c=>False.elim (he ⟨c,hpos i c⟩)
    have eq0:(∑c,traceTable H i c)=0:=by simp [hz]
    rw [show (∑c,traceTable H i c)=1 from H.normalized i] at eq0
    exact one_ne_zero eq0
  let c:=Classical.choose hx
  haveI:Nonempty (Σc:Fin H.count,Fin (H.dim c)):=⟨⟨c,⟨0,H.dim_pos c⟩⟩⟩
  exact Classical.choice (exists_arrowCover (D:=fun d:Fin H.count=>Fin (H.dim d)) E.diagram.source E.diagram.target E.diagram.edge)

def layout := E.diagram.display E.cover (H.faithful i) (H.faithful j)

abbrev All := Σc:Fin H.count,E.layout.Letter c
def index : E.All ≃ Fin (Fintype.card E.All) :=Fintype.equivFin _
def old (n:Fin (Fintype.card E.All)) : Fin H.count := (E.index.symm n).1
def label (n:Fin (Fintype.card E.All)) : E.layout.Letter (E.old n) :=(E.index.symm n).2

def refined : Flags I (G×ℝ) where
  count:=Fintype.card E.All
  dim n:=E.layout.dimension (E.label n)
  dim_pos n:=E.layout.dimension_pos (E.label n)
  grade n:=(H.grade (E.old n),E.layout.charge (E.label n))
  block h n:=(E.layout.U (E.label n))ᴴ*H.block h (E.old n)*E.layout.U (E.label n)
  faithful h n:=(H.faithful h (E.old n)).conjTranspose_mul_mul_same (isoFrame_injective (E.layout.U_iso (E.label n)))
  normalized h:=by
    let f:=fun x:E.All=>((E.layout.U x.2)ᴴ*H.block h x.1*E.layout.U x.2).trace.re
    calc _=∑x:E.All,f x := E.index.symm.sum_comp f
         _=∑c:Fin H.count,(H.block h c).trace.re := by
           rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl (fun c _=>E.layout.traces (H.block h) c)
         _=1 := H.normalized h

theorem refined_ratio (n:Fin E.refined.count) : E.refined.block i n=
      (Real.exp (E.refined.grade n).2:ℂ) • E.refined.block j n := E.layout.U_ratio (E.label n)

end NeutralEvidence
end Release007.Graded
#print axioms Release007.Graded.NeutralEvidence.refined
#print axioms Release007.Graded.NeutralEvidence.refined_ratio