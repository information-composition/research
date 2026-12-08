import Release007.AnalyticProjectorClass
/-! # Genuine class and effective-scale labels for all nonconstant flag families
The relation is a quotient by unitary dilation, and each representative scale
is unique. These are constructed, not extra labels supplied by a caller. -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace Release007.Analytic.ProjectorClass

structure Track where
  dim : ℕ
  dim_pos : 0<dim
  P : ℝ→Mat (Fin dim)
  analytic : EntryAnalytic P
  herm : ∀t,(P t).IsHermitian
  irred : Schur.Irreducible P
  varies : ∃t,P t≠P 0

def Related (p q : Track) : Prop := ∃r : ℝ,Matches p.P q.P r

instance trackSetoid : Setoid Track where
  r := Related
  iseqv := ⟨fun p => ⟨1,matches_refl p.P⟩,
    fun ⟨_,h⟩ => ⟨_,matches_symm h⟩,fun ⟨_,h⟩ ⟨_,h'⟩ => ⟨_,matches_trans h h'⟩⟩

abbrev FamilyClass := Quotient trackSetoid
def familyClass (p : Track) : FamilyClass := Quotient.mk trackSetoid p
def representative (q : FamilyClass) : Track := q.out

theorem related_rep (p : Track) : Related p (representative (familyClass p)) := by
  apply Quotient.exact (s:=trackSetoid)
  exact (Quotient.out_eq (familyClass p)).symm

def repScale (p : Track) : ℝ := Classical.choose (related_rep p)
theorem to_rep (p : Track) : Matches p.P (representative (familyClass p)).P (repScale p) :=
  Classical.choose_spec (related_rep p)
theorem repScale_pos (p : Track) : 0<repScale p := (to_rep p).1

private theorem Track.continuousP (p : Track) : Continuous p.P :=
  continuous_pi (fun i => continuous_pi (fun j => continuousOn_univ.1 (p.analytic i j).continuousOn))

/-- Two normalized analytic families coincide up to a unitary at the indicated
physical scales iff BOTH independently constructed labels match. -/
theorem effective_iff (p q : Track) {r s : ℝ} (_hr : 0<r) (hs : 0<s) :
    Matches q.P p.P (r/s) ↔ familyClass p=familyClass q ∧ r*repScale p=s*repScale q := by
  constructor
  · intro hm
    have hc : familyClass p=familyClass q := (Quotient.sound (s:=trackSetoid)
        (show Related q p from ⟨_,hm⟩)).symm
    have hp := to_rep p
    rw [hc] at hp
    have h := matches_trans hm hp
    have hsc := matches_unique (representative (familyClass q)).continuousP.continuousAt
      (representative (familyClass q)).varies h (to_rep q)
    refine ⟨hc,?_⟩
    field_simp [hs.ne'] at hsc
    linarith
  · rintro ⟨hc,he⟩
    have hp := to_rep p
    rw [hc] at hp
    have H := matches_trans (to_rep q) (matches_symm hp)
    have w : repScale q*(repScale p)⁻¹=r/s := by
      field_simp [(repScale_pos p).ne',hs.ne']
      linarith
    rwa [w] at H

/-- Nonzero local intertwiners cannot cross classes or effective scales, even
when spectra have multiplicities or physical shifts are incommensurate. -/
theorem class_labels_of_interval (p q : Track) (K : Matrix (Fin q.dim) (Fin p.dim) ℂ)
    (hK : K≠0) {r s a b : ℝ} (hr : 0<r) (hs : 0<s) (hab : a<b)
    (eqs : ∀t∈Set.Ioo a b,q.P (t/s)*K=K*p.P (t/r)) :
    familyClass p=familyClass q ∧ r*repScale p=s*repScale q := by
  haveI : Nonempty (Fin p.dim) := Fin.pos_iff_nonempty.1 p.dim_pos
  haveI : Nonempty (Fin q.dim) := Fin.pos_iff_nonempty.1 q.dim_pos
  exact (effective_iff p q hr hs).1 (local_matches p.P q.P p.analytic q.analytic p.irred q.irred
      p.herm q.herm K hK hr hs hab eqs)

#print axioms effective_iff
#print axioms class_labels_of_interval
end Release007.Analytic.ProjectorClass
