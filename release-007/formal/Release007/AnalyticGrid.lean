import Release007.AnalyticGuards
import Release007.AnalyticHingeRealization
/-! # Exact convex interpolants on a finite grid
Each piece is affine on any interval not straddling a chosen knot. Hence
one common grid yields simultaneous secants even when the underlying positive
hinges are not identical functions. -/
noncomputable section
open Set
open scoped BigOperators Topology
namespace Release007.Analytic.Binary
inductive GeneratedOn (S : Set ℝ) : (ℝ→ℝ)→Prop
  | affine (a b : ℝ) : GeneratedOn S (fun t => a+b*t)
  | step {g : ℝ→ℝ} (hg : GeneratedOn S g) (k d : ℝ) (hk : k∈S) (hd : 0≤d) :
      GeneratedOn S (fun t => g t+d*hinge k t)

theorem GeneratedOn.mono {S T : Set ℝ} {g : ℝ→ℝ} (h : GeneratedOn S g) (hm : S⊆T) :
    GeneratedOn T g := by
  induction h with
  | affine a b => exact .affine a b
  | step hg k d hk hd ih => exact .step ih k d (hm hk) hd

theorem GeneratedOn.forget {S : Set ℝ} {g : ℝ→ℝ} (h : GeneratedOn S g) : Generated g := by
  induction h with
  | affine a b => exact .affine a b
  | step hg k d hk hd ih => exact .step ih k d hd

/-- No open knot is equivalent to the needed linearity criterion for grid interpolation. -/
theorem GeneratedOn.affineOn_gap {S : Set ℝ} {g : ℝ→ℝ} (h : GeneratedOn S g) (l u : ℝ)
    (hf : ∀k∈S,k≤l ∨ u≤k) : ∃ a b : ℝ,∀t∈Icc l u,g t=a+b*t := by
  induction h with
  | affine a b => exact ⟨a,b,fun _ _ => rfl⟩
  | step hg k d hk hd ih =>
    obtain ⟨a,b,hg⟩ := ih
    rcases hf k hk with hL|hR
    · refine ⟨a-d*k,b+d,?_⟩
      intro t ht
      dsimp only
      rw [hg t ht,hinge,max_eq_left (sub_nonneg.2 (hL.trans ht.1))]
      ring
    · refine ⟨a,b,?_⟩
      intro t ht
      dsimp only
      rw [hg t ht,hinge,max_eq_right (sub_nonpos.2 (ht.2.trans hR)),mul_zero,add_zero]

theorem interpolant_supported (f : ℝ→ℝ) (hf : ConvexOn ℝ univ f) (s : Finset ℝ) :
    s.Nonempty → ∃ g : ℝ→ℝ, ∃ a b : ℝ, GeneratedOn (s : Set ℝ) g ∧
       (∀ x∈s, g x=f x) ∧ ∀ t, (∀ x∈s, x≤t) → g t=a+b*t ∧ g t≤f t := by
  classical
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step u s hlt ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hne
    · let b := f u - f (u-1)
      let a := f u - b*u
      have h1 : a+b*(u-1)=f (u-1) := by dsimp [a,b]; ring
      have h2 : a+b*u=f u := by dsimp [a]; ring
      refine ⟨fun t => a+b*t,a,b,.affine a b,?_,?_⟩
      · simpa using h2
      · intro t ht
        exact ⟨rfl,chord_below hf (by linarith : u-1<u) (ht u (by simp)) h1 h2⟩
    · obtain ⟨g,a,b,hG,hm,hR⟩ := ih hne
      let m := s.max' hne
      have hmm : m ∈ s := s.max'_mem hne
      have hmax : ∀ x∈s, x ≤ m := fun x hx => s.le_max' x hx
      have hmu : m < u := hlt m hmm
      have hprev := hR m hmax
      have hu := hR u (fun x hx => (hlt x hx).le)
      let d := (f u-g u)/(u-m)
      have hd : 0≤d := div_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hmu).le
      have he : d*(u-m)=f u-g u := div_mul_cancel₀ _ (sub_ne_zero.2 hmu.ne')
      let g' (t : ℝ) := g t+d*hinge m t
      let a' := a-d*m
      let b' := b+d
      have right (t : ℝ) (ht : m≤t) : g' t = a'+b'*t := by
        dsimp only [g',a',b',hinge]
        rw [max_eq_left (sub_nonneg.2 ht), (hR t (fun x hx => (hmax x hx).trans ht)).1]
        ring
      have hu' : g' u=f u := by
        dsimp only [g',hinge]; rw [max_eq_left (sub_nonneg.2 hmu.le),he]; ring
      have hm' (x : ℝ) (hx : x∈s) : g' x=f x := by
        dsimp only [g',hinge]; rw [max_eq_right (sub_nonpos.2 (hmax x hx)),mul_zero,add_zero,hm x hx]
      refine ⟨g',a',b',.step (hG.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)) m d (Finset.mem_insert_of_mem hmm) hd,?_,?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hu'
        · exact hm' _ hx
      · intro t ht
        have hut := ht u (Finset.mem_insert_self ..)
        have e := right t (hmu.le.trans hut)
        exact ⟨e,e.le.trans (chord_below hf hmu hut ((right m le_rfl).symm.trans (hm' m hmm))
          ((right u hmu.le).symm.trans hu'))⟩


theorem exact_cell {S : Finset ℝ} {f g : ℝ→ℝ} (hG : GeneratedOn (S:Set ℝ) g)
    (hfit : ∀x∈S,g x=f x) {a b t : ℝ} (ha : a∈S) (hb : b∈S) (hab : a<b)
    (ht : t∈Icc a b) (noKnots : ∀k∈S,k≤a ∨ b≤k) : g t=secant f a b t := by
  obtain ⟨u,v,h⟩ := hG.affineOn_gap a b noKnots
  rw [h t ht, secant,←hfit a ha,←hfit b hb,h a ⟨le_rfl,hab.le⟩,h b ⟨hab.le,le_rfl⟩]
  linear_combination v*(weighted_time hab t).symm

/-- A genuine finite nonnegative-hinge interpolant, not just independent approximations
or a postulated piecewise-affine function. Every protected adjacent half-cell equals the
original secant exactly, regardless of the mesh elsewhere. -/
theorem finite_grid_secants (f : ℝ→ℝ) (hf : ConvexOn ℝ univ f) (S : Finset ℝ) (hS : S.Nonempty) :
    ∃g : ℝ→ℝ, Generated g ∧ (∀x∈S,g x=f x) ∧
    ∀{a b t}, a∈S→b∈S→a<b→t∈Icc a b→(∀k∈S,k≤a ∨ b≤k)→g t=secant f a b t := by
  obtain ⟨g,u,v,hG,hfit,-⟩ := interpolant_supported f hf S hS
  exact ⟨g,hG.forget,hfit,fun ha hb hab ht hf' => exact_cell hG hfit ha hb hab ht hf'⟩

#print axioms interpolant_supported
#print axioms finite_grid_secants
end Release007.Analytic.Binary
