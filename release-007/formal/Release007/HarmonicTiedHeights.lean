import Release007.HarmonicHeightEquiv
import Release007.HarmonicLabelledComparator
/-! # All acquired finite rectangular channels on the actual flat height fibers -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X Y Z W N:Type} [Fintype X] [Fintype Y] [Fintype N]

theorem TiedRaw.reindex [Fintype Z] [Fintype W] (H:Graded.Flags I G) (b:I) (den:J→I)
    (src:X→Fin H.count) (dst:Y→Fin H.count) (p:Table I X) (q:Table I Y)
    (h:TiedRaw H b den src dst p q N) (e:Z≃X) (f:W≃Y) :
    TiedRaw H b den (src ∘ e) (dst ∘ f) (fun i z=>p i (e z)) (fun i w=>q i (f w)) N := by
  obtain ⟨K,ht,he,hr⟩:=h
  refine ⟨fun z w n=>K (e z) (f w) n,?_,?_,fun z w n j=>hr (e z) (f w) n j⟩
  · intro z
    change (1-∑w,∑n,(K (e z) (f w) n)ᴴ*K (e z) (f w) n).PosSemidef
    rw [f.sum_comp (fun y=>∑n,(K (e z) y n)ᴴ*K (e z) y n)]
    exact ht (e z)
  · intro i w
    exact (e.sum_comp (fun x=>∑n,K x (f w) n*((p i x:ℂ) • H.block i (src x))*(K x (f w) n)ᴴ)).trans (he i (f w))

variable [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]
  {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

theorem PrefixChoice.lower_flag (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p) (t:G) (v:ℝ)
    (w:S.FlatHeight a p t v) :
    S.localFlag (outerFlag a H t) ((S.heightEquiv a p hp t v) w).val=w.val.2 :=
  congrArg (fun z:S.FlatHeight a p t v=>z.val.2) (S.upper_lower a p hp t v w)

set_option maxHeartbeats 1000000 in
theorem PrefixChoice.tied_height (S:PrefixChoice H row ap d u) (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (hdim:∀c,H.dim c≤d) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (t:G) (hc:Graded.quantumSector p q a b H t) (v:ℝ)
    (hv:Induction.heightBelow (S.logDelta p q a b t) v) :
    ∃r:ℕ,TiedRaw S.prefixGraded (row none) (fun j=>row (some j))
      (fun z:S.FlatHeight a p t v=>z.val.2) (fun w:S.FlatHeight b q t v=>w.val.2)
      (fun i z=>p i z.val.1) (fun i w=>q i w.val.1) (Fin r) := by
  obtain ⟨r,raw⟩:=S.acquire_sector hd hu hs hdim p q hp hq a b t hc v hv
  have h:=S.labelled_comparator (outerFlag a H t) (outerFlag b H t) (sectorP H p a t) (sectorP H q b t) (Real.exp v) raw
  let L:=fun z:S.NestedHeight a p t v=>S.localFlag (outerFlag a H t) z.val
  let R:=fun w:S.NestedHeight b q t v=>S.localFlag (outerFlag b H t) w.val
  let f:=S.heightEquiv a p hp t v
  let g:=S.heightEquiv b q hq t v
  let P:=fun (i:I) (z:S.NestedHeight a p t v)=>p i z.val.1.val.1
  let Q:=fun (i:I) (w:S.NestedHeight b q t v)=>q i w.val.1.val.1
  have res:=TiedRaw.reindex S.prefixGraded (row none) (fun j=>row (some j)) L R P Q h f g
  have l:L ∘ f=fun z:S.FlatHeight a p t v=>z.val.2:=funext (S.lower_flag a p hp t v)
  have m:R ∘ g=fun w:S.FlatHeight b q t v=>w.val.2:=funext (S.lower_flag b q hq t v)
  rw [l,m] at res
  exact ⟨r,res⟩

end Release007.Harmonic
