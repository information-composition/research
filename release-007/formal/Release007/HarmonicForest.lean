import Release007.HarmonicPrefixFlags
import Release007.HarmonicCutRelative
/-! # Exact head/suffix data for arbitrary simultaneous physical occurrences, including exhausted ones -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J:Type} [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ}

inductive PrefixForest (d:ℕ) (u:J→ℝ) : (n:ℕ)→(Option J→Operator (Fin n))→Operator (Fin n)→Type
  | empty {A H} : PrefixForest d u 0 A H
  | active {n A H M} (hn:0<n) (t:PrefixTree d u n A H M) : PrefixForest d u n A H

def PrefixForest.cells {n A H} : PrefixForest d u n A H → List (PrefixCell n)
  | .empty => []
  | .active _ t => t.cells

def PrefixForest.score {n A H} : PrefixForest d u n A H → Option ℝ
  | .empty => none
  | @PrefixForest.active _ _ _ _ _ _ _ _ M _ _ => some M

theorem PrefixForest.score_active {n A H} (f:PrefixForest d u n A H) {M}
    (hm:f.score=some M) : 0<n ∧ TopHeight (normalizedMean d u A) H M := by
  cases f with
  | empty => cases hm
  | active hn t =>
    cases hm
    exact ⟨hn,by cases t <;> assumption⟩

/-- A rectangular orthogonal split certifies the exact complement range;
this is used for matched-layer recursion, not an assumption that spectator
states are diagonal across the two pieces. -/
theorem split_complement {D F G:Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] (U:Matrix D F ℂ) (V:Matrix D G ℂ)
    (ho:Uᴴ*V=0) (hp:U*Uᴴ+V*Vᴴ=1) :
    LinearMap.range V.mulVecLin=LinearMap.ker Uᴴ.mulVecLin := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change Uᴴ*ᵥ(V*ᵥx)=0
    rw [Matrix.mulVec_mulVec,ho,Matrix.zero_mulVec]
  · intro hz
    change Uᴴ*ᵥz=0 at hz
    refine ⟨Vᴴ*ᵥz,?_⟩
    have t:=congrArg (fun W:Operator D=>W*ᵥz) hp
    simpa only [Matrix.add_mulVec,←Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,zero_add,Matrix.one_mulVec] using t

/-- Slice package, indexed by its original list, so that recursion can track
exactly which old prefix/height/flag each newly exposed piece came from. -/
structure HeadStep {n A H M} (t:PrefixTree d u n A H M) where
  headDim : ℕ
  pos : 0<headDim
  tailDim : ℕ
  smaller : tailDim<n
  head : Matrix (Fin n) (Fin headDim) ℂ
  tail : Matrix (Fin n) (Fin tailDim) ℂ
  headIso : headᴴ*head=1
  tailIso : tailᴴ*tail=1
  rangeHead : LinearMap.range head.mulVecLin=prefixSpace d u A H M
  orth : headᴴ*tail=0
  complete : head*headᴴ+tail*tailᴴ=1
  forest : PrefixForest d u tailDim (fun j=>tailᴴ*A j*tail) (tailᴴ*H*tail)
  decompose : t.cells=⟨headDim,M,head,headIso⟩::(forest.cells.map (PrefixCell.into tail tailIso))

def PrefixTree.headStep {n A H M} (t:PrefixTree d u n A H M) (hn:0<n) : HeadStep t := by
  cases t with
  | @last n A H M ht hf =>
    let U:= (1:Operator (Fin n))
    let V:Matrix (Fin n) (Fin 0) ℂ:=0
    have hu:Uᴴ*U=1:=by simp [U]
    have hv:Vᴴ*V=1:=Subsingleton.elim _ _
    exact ⟨n,hn,0,hn,U,V,hu,hv,by simp [U,hf],by simp [V],by simp [U,V],.empty,rfl⟩
  | @next n A H M ht r m hr hm hn' U V hU hV hp ho hpart N hd rest =>
    exact ⟨r,hr,m,hn',U,V,hU,hV,hp,ho,hpart,.active hm rest,rfl⟩

theorem PrefixForest.cell_height_le {n A H} (f:PrefixForest d u n A H) (hn:0<n) {M}
    (hm:f.score=some M) (c) (hc:c∈f.cells) : c.height≤M := by
  cases f with
  | empty => cases hm
  | active hp t =>
    cases hm
    exact (t.cells_bounds hp c hc).2.2

end Release007.Harmonic

