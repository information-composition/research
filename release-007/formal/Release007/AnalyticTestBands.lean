import Release007.AnalyticFiberIdentity
import Release007.AnalyticGuardGeometry
/-! Exact finite input for Section 3's common-grid theorem. An occurrence's
coefficient may have either sign; hypotheses and target tails enter as an affine
term. The same function is reused every time a flag appears. -/
noncomputable section
open Set Filter
open scoped BigOperators
namespace Release007.Analytic.Binary
variable {F M T : Type*}
structure TestBand (F M : Type*) where
  flag : M→F
  coeff : M→ℝ
  scale : M→ℝ
  offset : ℝ
  slope : ℝ
  left : ℝ
  right : ℝ
  scale_pos : ∀i,0<scale i
  left_pos : 0<left
  lr : left≤right

namespace TestBand
variable [Fintype M]
def eval (P : TestBand F M) (f : F→ℝ→ℝ) : ℝ→ℝ :=
  signedTest P.coeff P.scale (fun i => f (P.flag i)) P.offset P.slope
def fibers (P : TestBand F M) (f : F→ℝ→ℝ) : Prop :=
  AffineFibers P.coeff P.scale (fun i => f (P.flag i)) P.left P.right
def band (P : TestBand F M) : Set ℝ := Icc P.left P.right
theorem continuous_eval (P : TestBand F M) (f : F→ℝ→ℝ) (hf : ∀i,Continuous (f i)) :
    Continuous (P.eval f) := by
  unfold eval signedTest
  apply Continuous.add (by fun_prop)
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul ((hf (P.flag i)).comp (continuous_id.div_const _)))
end TestBand

variable [Fintype T] [Fintype M]

/-- Collect literally all isolated zeros on nonidentity bands, the endpoints of
all bands and an unused positive seed. Nothing assumes a uniform order of zero. -/
theorem test_centers (P : T→TestBand F M) (f : F→ℝ→ℝ)
    (hnon : ∀k x,x∈(P k).band→0≤(P k).eval f x)
    (hpieces : ∀k,(P k).fibers f ∨ {x | x∈(P k).band ∧ (P k).eval f x=0}.Finite) :
    ∃Z : Finset ℝ, (∀z∈Z,0<z) ∧ (∀k,(P k).left∈Z ∧ (P k).right∈Z) ∧
      (∀k,¬(P k).fibers f→∀x∈(P k).band,x∉Z→0<(P k).eval f x) := by
  classical
  have local' (k : T) : ∃B : Finset ℝ, (∀z∈B,0<z) ∧ (P k).left∈B ∧ (P k).right∈B ∧
      (¬(P k).fibers f→∀x∈(P k).band,x∉B→0<(P k).eval f x) := by
    by_cases h : (P k).fibers f
    · exact ⟨{(P k).left,(P k).right},by simpa using And.intro (P k).left_pos ((P k).left_pos.trans_le (P k).lr),
      by simp,by simp,fun hh => (hh h).elim⟩
    let fin := (hpieces k).resolve_left h
    refine ⟨insert (P k).left (insert (P k).right fin.toFinset),?_,by simp,by simp,?_⟩
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl|hz
      · exact (P k).left_pos
      rcases Finset.mem_insert.1 hz with rfl|hz
      · exact (P k).left_pos.trans_le (P k).lr
      exact (P k).left_pos.trans_le (fin.mem_toFinset.1 hz).1.1
    · intro _ x hx hz
      refine lt_of_le_of_ne (hnon k x hx) ?_
      intro e
      exact hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (fin.mem_toFinset.2 ⟨hx,e.symm⟩)))
  choose B hp hl hr hn using local'
  let Z := Finset.univ.biUnion B
  have hBZ (k : T) {x : ℝ} (h : x∈B k) : x∈Z := Finset.mem_biUnion.2 ⟨k,Finset.mem_univ _,h⟩
  refine ⟨Z,?_,fun k => ⟨hBZ k (hl k),hBZ k (hr k)⟩,
     fun k hh x hx hn' => hn k hh x hx (fun h => hn' (hBZ k h))⟩
  intro z hz
  obtain ⟨k,_,h⟩ := Finset.mem_biUnion.1 hz
  exact hp k z h

/-- A common compact interpolation window and separated guard width for
every normalized occurrence, including independently scaled instances of
the same flag. The optional unit seed covers an empty family. -/
theorem common_center_geometry (P : T→TestBand F M) (Z : Finset ℝ)
    (hp : ∀z∈Z, 0<z) (hends : ∀k,(P k).left∈Z ∧ (P k).right∈Z) :
    ∃(W : Finset ℝ)(U δ : ℝ), 0≤U ∧ 0<δ ∧
      (∀w∈W,0<w) ∧ Separated W δ ∧ Separated Z δ ∧
      (∀k i z,z∈Z→z/(P k).scale i∈W) ∧
      (∀k i x,x∈(P k).band→x/(P k).scale i∈Icc 0 U) ∧
      (∀w∈W,0≤lower w δ ∧ upper w δ≤U) := by
  classical
  let W := insert (1:ℝ) (Finset.univ.biUnion (fun k : T => Finset.univ.biUnion
    (fun i : M => Z.image (· /(P k).scale i))))
  have hm (k i z) (hz : z∈Z) : z/(P k).scale i∈W :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k,Finset.mem_univ _,Finset.mem_biUnion.2
      ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hz⟩⟩)
  have hW (w) (hw : w∈W) : 0<w := by
    rcases Finset.mem_insert.1 hw with rfl|h
    · norm_num
    obtain ⟨k,_,h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨i,_,hz⟩ := Finset.mem_biUnion.1 h
    obtain ⟨z,hzpre,rfl⟩ := Finset.mem_image.1 hz
    exact div_pos (hp _ hzpre) ((P k).scale_pos i)
  let V := W ∪ Z
  obtain ⟨δ,hd,hsmall,hsep⟩ := finite_guard_width (fun v : V => v.val)
  have hSV : Separated V δ := fun x hx y hy h => hsep ⟨x,hx⟩ ⟨y,hy⟩ h
  have hSW : Separated W δ := fun x hx y hy h => hSV x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) h
  have hSZ : Separated Z δ := fun x hx y hy h => hSV x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) h
  have hne : W.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let H := W.max' hne
  have hH : 0<H := hW H (W.max'_mem hne)
  have hb (w) (hw : w∈W) : 0≤lower w δ ∧ upper w δ≤2*H := by
    have lw := hW w hw
    have hwH : w≤H := W.le_max' w hw
    constructor
    · exact mul_nonneg lw.le (by linarith)
    · dsimp [upper];nlinarith [mul_nonneg lw.le (show 0≤1-δ by linarith)]
  refine ⟨W,2*H,δ,by linarith,hd,hW,hSW,hSZ,hm,?_,hb⟩
  intro k i x hx
  have hri := (P k).scale_pos i
  have h := hb _ (hm k i (P k).right (hends k).2)
  have hrpos := div_pos ((P k).left_pos.trans_le (P k).lr) hri
  exact ⟨div_nonneg ((P k).left_pos.le.trans hx.1) hri.le,
    ((div_le_div_iff_of_pos_right hri).2 hx.2).trans ((le_upper hrpos.le hd.le).trans h.2)⟩

#print axioms test_centers
#print axioms common_center_geometry
end Release007.Analytic.Binary
