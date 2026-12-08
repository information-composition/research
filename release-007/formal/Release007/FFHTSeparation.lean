import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite-coordinate strict minimax principle from the open-set
geometric Hahn--Banach theorem. No compactness assumption is needed here.
Compactness is used later to make the pointwise strict margins uniform. -/
noncomputable section
open scoped BigOperators
open Set Finset

namespace Release007.StrictRaw.FFHT

theorem strict_feasible_of_weighted {J E : Type*}
    [Fintype J] [DecidableEq J] [AddCommMonoid E] [SMul ℝ E]
    (S : Set E) (hne : S.Nonempty) (pay : E → J → ℝ)
    (hconc : ∀ j, ConcaveOn ℝ S (fun x => pay x j))
    (hw : ∀ w : J → ℝ, w ∈ stdSimplex ℝ J →
      ∃ x ∈ S, 0 < ∑ j, w j * pay x j) :
    ∃ x ∈ S, ∀ j, 0 < pay x j := by
  classical
  by_cases hJ : Nonempty J
  · letI : Nonempty J := hJ
    let C : Set (J → ℝ) := {z | ∃ x ∈ S, ∀ j, z j < pay x j}
    have hCeq : C = ⋃ x : S, ⋂ j : J, {z : J → ℝ | z j < pay x.1 j} := by
      ext z
      simp only [C, mem_setOf_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨⟨x,hx⟩,h⟩
      · rintro ⟨x,h⟩
        exact ⟨x.1,x.2,h⟩
    have hCopen : IsOpen C := by
      rw [hCeq]
      exact isOpen_iUnion (fun x : S => isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_apply j) continuous_const)
    have hCconv : Convex ℝ C := by
      intro z hz v hv a b ha hb hab
      obtain ⟨x,hx,hzx⟩ := hz
      obtain ⟨y,hy,hvy⟩ := hv
      let j0 : J := Classical.choice hJ
      refine ⟨a • x + b • y, (hconc j0).1 hx hy ha hb hab, ?_⟩
      intro j
      have h := (hconc j).2 hx hy ha hb hab
      change a * pay x j + b * pay y j ≤ pay (a • x + b • y) j at h
      change a * z j + b * v j < pay (a • x + b • y) j
      have hxj := hzx j
      have hyj := hvy j
      have pos : 0 < a * (pay x j - z j) + b * (pay y j - v j) := by
        by_cases ha0 : a = 0
        · have hbpos : 0 < b := by linarith
          rw [ha0, zero_mul, zero_add]
          exact mul_pos hbpos (sub_pos.mpr hyj)
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (sub_pos.mpr hxj))
            (mul_nonneg hb (sub_nonneg.mpr hyj.le))
      nlinarith
    by_contra hnone
    have h0 : (0 : J → ℝ) ∉ C := by
      intro hz
      obtain ⟨x,hx,h⟩ := hz
      exact hnone ⟨x,hx,by simpa using h⟩
    obtain ⟨l,hl⟩ := geometric_hahn_banach_open_point hCconv hCopen h0
    let w : J → ℝ := fun j => l (Pi.single j 1)
    have hlsum (z : J → ℝ) : l z = ∑ j, w j * z j := by
      calc
        l z = l (∑ j, Pi.single j (z j)) := by
          rw [LinearMap.sum_single_apply (fun _ : J => ℝ)]
        _ = ∑ j, l (Pi.single j (z j)) := map_sum l _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          have he : Pi.single j (z j) = z j • (Pi.single j 1 : J → ℝ) := by
            funext k
            by_cases hk : k = j
            · subst k; simp
            · simp [Pi.single_eq_of_ne hk]
          rw [he,l.map_smul]
          change z j * w j = w j * z j
          ring
    obtain ⟨x0,hx0⟩ := hne
    let z0 : J → ℝ := fun j => pay x0 j - 1
    have hz0 : z0 ∈ C := ⟨x0,hx0,fun j => by dsimp [z0]; linarith⟩
    have hl0 : l z0 < 0 := by simpa using hl z0 hz0
    have hwnn (j : J) : 0 ≤ w j := by
      by_contra hneg
      have hn : w j < 0 := lt_of_not_ge hneg
      let t : ℝ := (|l z0| + 1) / (-w j)
      have ht : 0 < t := div_pos (by positivity) (by linarith)
      let z : J → ℝ := z0 - t • (Pi.single j (1:ℝ) : J → ℝ)
      have hz : z ∈ C := by
        refine ⟨x0,hx0,?_⟩
        intro k
        have hk : z0 k < pay x0 k := by dsimp [z0]; linarith
        by_cases he : k = j
        · subst k
          change z0 j - t * (Pi.single j (1:ℝ) : J → ℝ) j < _
          simp only [Pi.single_eq_same,mul_one]
          linarith
        · change z0 k - t * (Pi.single j (1:ℝ) : J → ℝ) k < _
          simp [Pi.single_eq_of_ne he,hk]
      have hlt : l z < 0 := by simpa using hl z hz
      have hm : t * w j = -(|l z0| + 1) := by
        dsimp [t]
        field_simp [hn.ne]
      have hcalc : l z = l z0 - t*w j := by
        change l (z0 - t • (Pi.single j 1 : J → ℝ)) = l z0 - t * w j
        rw [map_sub,l.map_smul]
        rfl
      rw [hcalc,hm] at hlt
      linarith [neg_abs_le (l z0)]
    let W : ℝ := ∑ j, w j
    have hWnn : 0 ≤ W := Finset.sum_nonneg fun j _ => hwnn j
    have hW : 0 < W := by
      by_contra h
      have hz : W = 0 := le_antisymm (le_of_not_gt h) hWnn
      have hzero (j : J) : w j = 0 := by
        have hle : w j ≤ W := Finset.single_le_sum (fun k _ => hwnn k) (Finset.mem_univ _)
        rw [hz] at hle
        exact le_antisymm hle (hwnn j)
      rw [hlsum] at hl0
      simp [hzero] at hl0
    let wn : J → ℝ := fun j => w j / W
    have hws : wn ∈ stdSimplex ℝ J := by
      constructor
      · intro j
        exact div_nonneg (hwnn j) hW.le
      · change (∑ j, w j / W) = 1
        have he : (∑ j, w j / W) = W / W := by
          simp only [div_eq_mul_inv,←Finset.sum_mul]; rfl
        rw [he]
        exact div_self hW.ne'
    obtain ⟨x,hx,hp⟩ := hw wn hws
    have hval : 0 < l (pay x) := by
      rw [hlsum]
      have he : (∑ j, w j * pay x j) = W * (∑ j, wn j * pay x j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [wn]
        field_simp [hW.ne']
      rw [he]
      exact mul_pos hW hp
    let eps : ℝ := l (pay x) / (2 * W)
    have heps : 0 < eps := div_pos hval (by positivity)
    let z : J → ℝ := pay x - eps • fun _ => (1:ℝ)
    have hz : z ∈ C := ⟨x,hx,fun j => by change pay x j - eps * 1 < pay x j; linarith⟩
    have hlt : l z < 0 := by simpa using hl z hz
    have hone : l (fun _ : J => (1:ℝ)) = W := by simp [hlsum,W]
    have hcalc : l z = l (pay x) - eps * W := by
      simp [z,l.map_sub,l.map_smul,hone]
    have hm : eps * W = l (pay x) / 2 := by
      dsimp [eps]
      field_simp [hW.ne']
    rw [hcalc,hm] at hlt
    linarith
  · haveI : IsEmpty J := not_nonempty_iff.mp hJ
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,fun j => isEmptyElim j⟩

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.strict_feasible_of_weighted
