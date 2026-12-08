import Release007.HarmonicLevels
/-! # A simultaneous one-occurrence peel, with original target coordinates tracked across the residual -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J:Type} [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ}

/-- Full local data when a global layer hits only some occurrences.
Entries below that height are kept as the identical suffix. -/
structure ForestClip {n A H} (f:PrefixForest d u n A H) (θ:ℝ) where
  head:PrefixCell n
  headEq:f.atLevel θ=head
  m:ℕ
  tail:Matrix (Fin n) (Fin m) ℂ
  tailIso:tailᴴ*tail=1
  orth:head.frameᴴ*tail=0
  complete:head.frame*head.frameᴴ+tail*tailᴴ=1
  numer:Operator (Fin m)
  den:Option J→Operator (Fin m)
  numer_eq:numer=tailᴴ*H*tail
  den_eq:∀j,den j=tailᴴ*A j*tail
  rest:PrefixForest d u m den numer
  below:∀v,rest.score=some v→v<θ
  le:m≤n
  lt:f.score=some θ→m<n
  top_range:f.score=some θ→LinearMap.range head.frame.mulVecLin=prefixSpace d u A H θ
  lower_zero:f.score≠some θ→head.frame=0
  at_other:∀w,w≠θ→f.atLevel w=(rest.atLevel w).into tail tailIso

def frozen_clip {n A H} (f:PrefixForest d u n A H) (θ:ℝ) (hn:f.score≠some θ)
    (hz:f.atLevel θ=PrefixCell.zero n θ) (hb:∀v,f.score=some v→v<θ) : ForestClip f θ where
  head:=PrefixCell.zero n θ
  headEq:=hz
  m:=n
  tail:=1
  tailIso:=by simp
  orth:=by simp [PrefixCell.zero]
  complete:=by simp [PrefixCell.zero]
  numer:=H
  den:=A
  numer_eq:=by simp
  den_eq:=by simp
  rest:=f
  below:=hb
  le:=le_rfl
  lt h:=False.elim (hn h)
  top_range h:=False.elim (hn h)
  lower_zero _:=rfl
  at_other _ _:=by simp

/-- Computing the simultaneous head requires no new basis choice: it is the
stored canonical frame if tied, and the empty frame if strictly below. -/
def PrefixForest.clip {n A H} (f:PrefixForest d u n A H) (θ:ℝ)
    (bound:∀M,f.score=some M→M≤θ) : ForestClip f θ := by
  cases f with
  | empty =>
    exact frozen_clip .empty θ (by simp [PrefixForest.score]) rfl (fun _ he=>by cases he)
  | @active n A H M hn t =>
    by_cases he:M=θ
    · subst θ
      cases t with
      | @last n A H M top full =>
        let V:Matrix (Fin n) (Fin 0) ℂ:=0
        let hV:Vᴴ*V=1:=Subsingleton.elim _ _
        exact {
          head:=⟨n,M,1,by simp⟩
          headEq:=by simp [PrefixForest.atLevel,PrefixTree.atLevel]
          m:=0
          tail:=V
          tailIso:=hV
          orth:=by simp [V]
          complete:=by simp [V]
          numer:=Vᴴ*H*V
          den:=fun j=>Vᴴ*A j*V
          numer_eq:=rfl
          den_eq:=fun _=>rfl
          rest:=.empty
          below:=fun _ he=>by cases he
          le:=Nat.zero_le _
          lt:=fun _=>hn
          top_range:=fun _=>by simp [full]
          lower_zero:=fun h=>False.elim (h rfl)
          at_other:=fun w hw=>by simp [PrefixForest.atLevel,PrefixTree.atLevel,Ne.symm hw] }
      | @next n A H M top r m hr hm hlt U V hu hv hp ho part N desc ts =>
        exact {
          head:=⟨r,M,U,hu⟩
          headEq:=by simp [PrefixForest.atLevel,PrefixTree.atLevel]
          m:=m
          tail:=V
          tailIso:=hv
          orth:=ho
          complete:=part
          numer:=Vᴴ*H*V
          den:=fun j=>Vᴴ*A j*V
          numer_eq:=rfl
          den_eq:=fun _=>rfl
          rest:=.active hm ts
          below:=fun v he=>(Option.some.inj he) ▸ desc
          le:=hlt.le
          lt:=fun _=>hlt
          top_range:=fun _=>hp
          lower_zero:=fun h=>False.elim (h rfl)
          at_other:=fun w hw=>by simp [PrefixForest.atLevel,PrefixTree.atLevel,Ne.symm hw] }
    · have hlt:M<θ:=lt_of_le_of_ne (bound M rfl) he
      exact frozen_clip (.active hn t) θ (fun eq=>he (Option.some.inj eq))
        (t.above_empty θ hlt) (fun v eq=>(Option.some.inj eq) ▸ hlt)

/-- Removing a matched top preserves every other height's exact raw
spectator/anchor coefficient after compression to the residual. -/
theorem ForestClip.mass_other {n A H} {f:PrefixForest d u n A H} {θ:ℝ} (c:ForestClip f θ)
    (w:ℝ) (hw:w≠θ) (B:Operator (Fin n)) :
    (f.atLevel w).amount B=(c.rest.atLevel w).amount (c.tailᴴ*B*c.tail) := by
  rw [c.at_other w hw,PrefixCell.amount_into]

end Release007.Harmonic

