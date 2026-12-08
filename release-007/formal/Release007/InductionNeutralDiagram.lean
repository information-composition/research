import Release007.InductionRawCompression

/-! All neutral sectors are reduced together. Reduced states and CP witnesses
are constructed from the very same original rectangular Kraus maps; the scalar
commutant is a theorem about their common reducing components. This proves
orthogonal log-ratio charge splitting without a pooled-stationarity premise. -/
noncomputable section
namespace Release007.Induction.Neutral
open Matrix Quadratic Oblique
open scoped BigOperators MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
universe u v w j
variable {C:Type*} [Fintype C] [DecidableEq C] {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]

structure Family (A B:(c:C)→Operator (D c)) where
  Sector:Type u
  Z:Sector→Type v
  W:Sector→Type w
  V:Sector→Type j
  [fiZ:(g:Sector)→Fintype (Z g)]
  [fiW:(g:Sector)→Fintype (W g)]
  [fiV:(g:Sector)→Fintype (V g)]
  src:(g:Sector)→Z g→C
  dst:(g:Sector)→W g→C
  p:(g:Sector)→Z g→ℝ
  q:(g:Sector)→Z g→ℝ
  r:(g:Sector)→W g→ℝ
  u':(g:Sector)→W g→ℝ
  p_pos:∀g z,0<p g z
  q_pos:∀g z,0<q g z
  r_pos:∀g w,0<r g w
  u_pos:∀g w,0<u' g w
  K:(g:Sector)→KFamily (fun z=>D (src g z)) (fun w=>D (dst g w)) (V g)
  tp:∀g,tpFamily (K g)
  mapA:∀g w,mapped (K g) (scaled (src g) A (p g)) w=scaled (dst g) A (r g) w
  mapB:∀g w,mapped (K g) (scaled (src g) B (q g)) w=scaled (dst g) B (u' g) w
  neutral:∀g,rawTest (src g) (dst g) (p g) (q g) (r g) (u' g)
attribute [instance] Family.fiZ Family.fiW Family.fiV

namespace Family
variable {A B:(c:C)→Operator (D c)} (F:Family A B)
abbrev Edge:=Σg:F.Sector,F.Z g × F.W g × F.V g
def source (e:F.Edge):C:=F.src e.1 e.2.1
def target (e:F.Edge):C:=F.dst e.1 e.2.2.1
def edge (e:F.Edge):Matrix (D (F.target e)) (D (F.source e)) ℂ:=F.K e.1 e.2.1 e.2.2.1 e.2.2.2
def shift (e:F.Edge):ℝ := logRatio (F.p e.1) (F.q e.1) e.2.1-logRatio (F.r e.1) (F.u' e.1) e.2.2.1
abbrev Cover:=ArrowCover F.source F.target F.edge
variable (L:F.Cover)
def block (H:(c:C)→Operator (D c)) (b:L.idx) (c:C):Operator (Fin (L.size b c)) :=
  (L.frame b c)ᴴ*H c*L.frame b c
def small (b:L.idx) (g:F.Sector) := compK (F.K g) (fun z=>L.frame b (F.src g z)) (fun w=>L.frame b (F.dst g w))
def smallEdge (b:L.idx) (e:F.Edge) := (L.frame b (F.target e))ᴴ*F.edge e*L.frame b (F.source e)

theorem faithful (H:(c:C)→Operator (D c)) (h:∀c,(H c).PosDef) (b:L.idx) (c:C):(F.block L H b c).PosDef :=
  (h c).conjTranspose_mul_mul_same (isoFrame_injective (L.iso b c))

theorem smallTP (b:L.idx) (g:F.Sector) : tpFamily (F.small L b g) := comp_tp _ _ _
  (fun z=>L.iso b (F.src g z)) (fun w=>L.iso b (F.dst g w)) (F.tp g) (fun z w k=>L.reduce b ⟨g,z,w,k⟩)

theorem smallMap (H:(c:C)→Operator (D c)) (b:L.idx) (g:F.Sector) (p:F.Z g→ℝ) (q:F.W g→ℝ)
    (hm:∀w,mapped (F.K g) (scaled (F.src g) H p) w=scaled (F.dst g) H q w) (w:F.W g) :
    mapped (F.small L b g) (scaled (F.src g) (F.block L H b) p) w=scaled (F.dst g) (F.block L H b) q w := by
  have hh:=comp_map (F.K g) (fun z=>L.frame b (F.src g z)) (fun v=>L.frame b (F.dst g v))
      (fun z v k=>L.reduceStar b ⟨g,z,v,k⟩) _ _ hm w
  simpa only [small,block,scaled,Matrix.mul_smul,Matrix.smul_mul] using hh

def spec (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef) (b:L.idx) (c:C) :
    Resolution (Fin (L.size b c)) (F.block L A b c*(F.block L B b c)⁻¹) :=
  faithfulResolution _ _ (F.faithful L A ha b c) (F.faithful L B hb b c)

theorem small_shifts (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef) (b:L.idx) (g:F.Sector) :
    let Q:=fun c=>F.block L A b c*(F.block L B b c)⁻¹
    (∀z w k,Q (F.dst g w)*F.small L b g z w k=(Real.exp (F.shift ⟨g,z,w,k⟩):ℂ) •
      (F.small L b g z w k*Q (F.src g z))) ∧
    (∀z w k,Oblique.effect (F.spec L ha hb b (F.dst g w))*F.small L b g z w k=
      F.small L b g z w k*Oblique.effect (F.spec L ha hb b (F.src g z))) :=
  raw_pair_neutral (F.src g) (F.dst g) _ _ (F.faithful L A ha b) (F.faithful L B hb b)
    (F.p g) (F.q g) (F.r g) (F.u' g) (F.p_pos g) (F.q_pos g) (F.r_pos g) (F.u_pos g)
    (F.small L b g) (F.smallTP L b g) (F.smallMap L A b g _ _ (F.mapA g))
    (F.smallMap L B b g _ _ (F.mapB g)) (F.neutral g) (F.spec L ha hb b)

theorem spec_orthogonal (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef) (b:L.idx) (c:C) (x:ℝ) :
    ((F.spec L ha hb b c).proj x).IsHermitian := by
  let S:=F.spec L ha hb b
  obtain ⟨z,hz⟩:=L.scalar b (fun d=>Oblique.effect (S d)) (fun d=>effect_hermitian _)
    (fun e=>(F.small_shifts L ha hb b e.1).2 e.2.1 e.2.2.1 e.2.2.2)
  cases isEmpty_or_nonempty (Fin (L.size b c))
  · exact Subsingleton.elim _ _
  · exact selfadjoint_of_effect (S c) (scalar_effect_is_one _ (hz c)) x

theorem spec_transports (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef) (b:L.idx) (e:F.Edge) (x:ℝ) :
    (F.spec L ha hb b (F.target e)).proj (x+F.shift e)*F.smallEdge L b e=
    F.smallEdge L b e*(F.spec L ha hb b (F.source e)).proj x :=
  transports _ _ _ _ ((F.small_shifts L ha hb b e.1).1 e.2.1 e.2.2.1 e.2.2.2) x

end Family
end Release007.Induction.Neutral
#print axioms Release007.Induction.Neutral.Family.spec_orthogonal
#print axioms Release007.Induction.Neutral.Family.spec_transports