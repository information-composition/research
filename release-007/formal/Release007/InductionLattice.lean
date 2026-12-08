import Release007.InductionRational
import Release007.InductionSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Actual Euclidean/integral lattice convex hulls imply the exact cyclic
absorption used by the Laurent/selection argument, including simultaneous padding.
No rational-certificate premise is left over for integer coordinates. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators Pointwise

/-- Clear finitely many nonnegative rational weights to natural multiplicities. -/
theorem natural_multiplicities {ι : Type*} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : ι → ℕ, ∀ i, (c i : ℚ) = (N:ℚ)*w i := by
  classical
  let N := ∏ i, (w i).den
  have hn : 0 < N := Finset.prod_pos (fun i _ => (w i).den_pos)
  have hd (i : ι) : (w i).den ∣ N := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
  choose k hk using hd
  let c := fun i => (w i).num.toNat*k i
  refine ⟨N,hn,c,fun i => ?_⟩
  have hnum : ((w i).num.toNat:ℚ) = ((w i).num:ℚ) := by
    calc
      _ = (((((w i).num.toNat : ℕ) : ℤ)):ℚ) := by simp only [Int.cast_natCast]
      _ = _ := by rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hw i))]
  have hdn : ((w i).den:ℚ) ≠ 0 := by exact_mod_cast (w i).den_ne_zero
  have he : ((w i).num:ℚ) = w i * ((w i).den:ℚ) := (div_eq_iff hdn).mp (w i).num_div_den
  dsimp only [c]
  rw [hk i,Nat.cast_mul,Nat.cast_mul,hnum,he]
  ring

/-- The real-convex-hull hypothesis in §6.1 really yields an integer cycle
certificate: choose a rational simplex, clear denominators, enumerate copies. -/
theorem lattice_cycleCert_of_mem_convexHull {d : Type*} (B : Finset (d → ℤ)) (x : d → ℤ)
    (hx : latticeReal x ∈ convexHull ℝ (latticeReal '' (B : Set (d → ℤ)))) :
    CycleCert x B := by
  classical
  obtain ⟨ι,ffi,z,w,hmem,hpos,hs,hxw⟩ := lattice_rational_barycenter B x hx
  letI := ffi
  obtain ⟨N,hN,c,hc⟩ := natural_multiplicities w (fun i => (hpos i).le)
  have hcn : ∑ i, c i = N := by
    have h : ∑ i, (c i:ℚ) = (N:ℚ) := by simp_rw [hc]; rw [← Finset.mul_sum,hs,mul_one]
    exact_mod_cast h
  have hcw : ∑ i,c i • z i = N • x := by
    funext j
    have hh : ∑ i,(c i:ℚ)*(z i j:ℚ) = (N:ℚ)*(x j:ℚ) := by
      simp_rw [hc,mul_assoc,← Finset.mul_sum,hxw j]
    simp only [Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul]
    exact_mod_cast hh
  let n := Fintype.card (Σ i, Fin (c i))
  let e : Fin n ≃ (Σ i, Fin (c i)) := (Fintype.equivFin _).symm
  let a : ℕ → d → ℤ := fun t => if ht : t < n then z (e ⟨t,ht⟩).1 else x
  have hen : n = N := by simp [n,Fintype.card_sigma,hcn]
  have heval (i : Fin n) : a i = z (e i).1 := by simp [a,i.isLt]
  refine ⟨n,a,hen ▸ hN,fun t ht => ?_,?_⟩
  · simpa [a,ht] using hmem (e ⟨t,ht⟩).1
  · calc
      ∑ j ∈ Finset.range n, a j = ∑ j : Fin n, a j := (Fin.sum_univ_eq_sum_range a n).symm
      _ = ∑ j : Fin n, z (e j).1 := Finset.sum_congr rfl fun i _ => heval i
      _ = ∑ j : (Σ i, Fin (c i)), z j.1 := e.sum_comp (fun j => z j.1)
      _ = ∑ i, c i • z i := by rw [Fintype.sum_sigma]; simp
      _ = n • x := hcw.trans (congrArg (fun k : ℕ => k • x) hen.symm)

/-- Proposition §6.1 including the input geometric criterion as printed. -/
theorem lattice_cyclic_absorption {d : Type*} (D B : Finset (d → ℤ))
    (h : ∀ x ∈ D, latticeReal x ∈ convexHull ℝ (latticeReal '' (B : Set (d → ℤ)))) :
    ∃ S : Finset (d → ℤ), S.Nonempty ∧ Absorbs D B S := by
  classical
  exact cycleCert_absorb D B (fun x hx => lattice_cycleCert_of_mem_convexHull B x (h x hx))

end Release007.Induction
#print axioms Release007.Induction.lattice_cyclic_absorption