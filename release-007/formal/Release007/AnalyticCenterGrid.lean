import Release007.AnalyticGuardGeometry
/-! Centered multiplicative protected meshes. The order of choices is literal:
coarse tolerance → relative protection width → arbitrary fine tolerance. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Release007.Analytic.Binary
variable {F : Type*} [Fintype F]

theorem center_approximants (f : F→ℝ→ℝ) (hf : ∀i,ConvexOn ℝ univ (f i))
    (L U C : ℝ) (hLU : L≤U) (hC : 0<C) (hc : ∀i,ContinuousOn (f i) (Icc L U))
    (W : Finset ℝ) (hW : ∀w∈W,0<w) {δ : ℝ} (hδ : 0<δ)
    (hsep : Separated W δ) (hbox : ∀w∈W,L≤lower w δ ∧ upper w δ≤U) :
    ∃e∈Ioo 0 δ,∀D>0,∃(S : Finset ℝ)(g : F→ℝ→ℝ),
      W⊆S ∧ (∀i, GeneratedOn (S:Set ℝ) (g i)) ∧ (∀i x,x∈S→g i x=f i x) ∧
      (∀i,∀z∈W,∀b x,x∈Icc (halfLo z e b) (halfHi z e b) →
                g i x=secant (f i) (halfLo z e b) (halfHi z e b) x) ∧
      (∀i x,x∈Icc L U→|g i x-f i x|≤C) ∧
      (∀i x,x∈Icc L U→(∀w∈W,x∉Ioo (lower w e) (upper w e))→|g i x-f i x|≤D) := by
  classical
  obtain ⟨d,hd,H⟩ := two_tolerance_grid (J:=W × Bool) f hf L U C hC hc
  have hsmall : ∀ᶠ e : ℝ in 𝓝 (0:ℝ),∀w:W,w.val*e<d := by
    apply Filter.eventually_all.2
    intro w
    have h : Tendsto (fun e:ℝ => w.val*e) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_id : Tendsto (fun x:ℝ=>x) (𝓝 0) (𝓝 0)) :
        Tendsto (fun e : ℝ => w.val*e) (𝓝 0) (𝓝 (w.val*0)))
    exact h.eventually (gt_mem_nhds hd)
  have hp : ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he0,heδ,heD⟩ := (hp.and
      (((gt_mem_nhds hδ).and hsmall).filter_mono nhdsWithin_le_nhds)).exists
  let B (w : ℝ) : Finset ℝ := {lower w e,w,upper w e}
  let A := insert L (insert U (W.biUnion B))
  have hWA (w) (hw : w∈W) : w∈A := by
    apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem;exact Finset.mem_biUnion.2 ⟨w,hw,by simp [B]⟩
  have hcases (w x) (hw : w∈W) (hx : x∈B w) : x∈Icc (lower w e) (upper w e) := by
    have h₁ := lower_le (hW w hw).le he0.le
    have h₂ := le_upper (hW w hw).le he0.le
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> constructor <;> linarith
  have hwide (w x) (hw : w∈W) (hx : x∈Icc (lower w e) (upper w e)) :
      x∈Icc (lower w δ) (upper w δ) :=
    ⟨(lower_le_lower (hW w hw).le heδ.le).trans hx.1,hx.2.trans (upper_le_upper (hW w hw).le heδ.le)⟩
  have hbound (x) (hx : x∈A) : x∈Icc L U := by
    rcases Finset.mem_insert.1 hx with rfl|hx
    · exact ⟨le_rfl,hLU⟩
    rcases Finset.mem_insert.1 hx with rfl|hx
    · exact ⟨hLU,le_rfl⟩
    obtain ⟨w,hw,hm⟩ := Finset.mem_biUnion.1 hx
    have hh := hwide w x hw (hcases w x hw hm)
    exact ⟨(hbox w hw).1.trans hh.1,hh.2.trans (hbox w hw).2⟩
  let lo (j : W × Bool) := halfLo j.1.val e j.2
  let hi (j : W × Bool) := halfHi j.1.val e j.2
  have hends (j : W × Bool) : lo j∈A ∧ hi j∈A := by
    rcases j with ⟨⟨z,hz⟩,q⟩
    have hmem : ∀x∈B z,x∈A := fun x h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨z,hz,h⟩))
    cases q <;> constructor <;> apply hmem <;> simp [B,lo,hi,halfLo,halfHi]
  have hguard (x) (hx : x∈A) (j : W × Bool) : x∉Ioo (lo j) (hi j) := by
    intro hin
    rcases j with ⟨⟨z,hz⟩,q⟩
    have zz := half_bounds (hW z hz).le he0.le q
    have nx : x∈Ioo (lower z e) (upper z e) := ⟨zz.1.trans_lt hin.1,hin.2.trans_le zz.2⟩
    have nw := hwide z x hz ⟨nx.1.le,nx.2.le⟩
    rcases Finset.mem_insert.1 hx with rfl|hx
    · exact (not_lt_of_ge ((hbox z hz).1.trans (lower_le_lower (hW z hz).le heδ.le))) nx.1
    rcases Finset.mem_insert.1 hx with rfl|hx
    · exact (not_lt_of_ge ((upper_le_upper (hW z hz).le heδ.le).trans (hbox z hz).2)) nx.2
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.1 hx
    have e' := separated_centers hsep hW heδ.le hz hv nw (hcases v x hv hxv)
    subst v
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hxv
    have hlow := lower_le (hW z hz).le he0.le
    have hhigh := le_upper (hW z hz).le he0.le
    rcases hxv with rfl|rfl|rfl <;> cases q <;> simp [lo,hi,halfLo,halfHi] at hin <;> linarith
  have hwidth (j : W × Bool) : lo j<hi j ∧ hi j-lo j<d :=
    ⟨(half_width (hW j.1 j.1.2) he0 j.2).1,
     (half_width (hW j.1 j.1.2) he0 j.2).2.trans_lt (heD j.1)⟩
  refine ⟨e,⟨he0,heδ⟩,?_⟩
  intro D hD
  obtain ⟨S,g,hAS,hG,hfit,heq,hcoarse,hfine⟩ := H lo hi A
    (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    hbound hends hguard hwidth D hD
  refine ⟨S,g,fun x hx => hAS (hWA x hx),hG,hfit,?_,hcoarse,?_⟩
  · exact fun i z hz q x hx => heq i (⟨z,hz⟩,q) x hx
  · intro i x hx hw
    apply hfine i x hx
    intro j hmem
    have hh := half_bounds (hW _ j.1.2).le he0.le j.2
    exact hw _ j.1.2 ⟨hh.1.trans_lt hmem.1,hmem.2.trans_le hh.2⟩

#print axioms center_approximants
end Release007.Analytic.Binary
