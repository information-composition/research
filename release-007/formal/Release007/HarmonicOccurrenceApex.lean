import Release007.HarmonicOccurrences
/-! # Extracting individual maximizing-pullback information from an actual occurrence comparator with exhausted sources -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I X Y N:Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype N]
  {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I}

abbrev PureChannel (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (N:Type) :=
  Channel (fun x=>Fin (S x).dim) (fun y=>Fin (T y).dim) N
abbrev weightedRows {X:Type} (S:X→OccMemory row ap d u) (p:Table I X) :=
  fun i x=>(p i x:ℂ) • (S x).block i

lemma matrix_zero_empty_dom {D:Type} {n:ℕ} (K:Matrix D (Fin n) ℂ) (hn:¬0<n) : K=0 := by
  haveI : IsEmpty (Fin n) := ⟨fun z=>by have:=z.isLt;omega⟩
  exact Subsingleton.elim _ _

abbrev ActiveBranch (S:X→OccMemory row ap d u) (N:Type) := {z:X×N//0<(S z.1).dim}

theorem active_row (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (K:PureChannel S T N) (he:RowEvents (weightedRows S p) (weightedRows T q) K) (i:I) (y:Y) :
    ∑z:ActiveBranch S N,K z.val.1 y z.val.2*((p i z.val.1:ℂ) • (S z.val.1).block i)*(K z.val.1 y z.val.2)ᴴ=
      (q i y:ℂ) • (T y).block i := by
  have ex : (∑z:X×N,K z.1 y z.2*((p i z.1:ℂ) • (S z.1).block i)*(K z.1 y z.2)ᴴ)=(q i y:ℂ) • (T y).block i := by
    simpa only [Fintype.sum_prod_type] using he i y
  rw [←ex]
  apply sum_supported_subtype (fun z:X×N=>0<(S z.1).dim)
    (fun z:X×N=>K z.1 y z.2*((p i z.1:ℂ) • (S z.1).block i)*(K z.1 y z.2)ᴴ)
  intro z hz
  rw [matrix_zero_empty_dom (K z.1 y z.2) hz,Matrix.zero_mul,Matrix.zero_mul]

theorem physical_gamma (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (x:X) (y:Y) (row:Option J→I) (j:J) :
    anchorRatio (fun j=>p (row j) x) j/anchorRatio (fun j=>q (row j) y) j=
      (physicalRatio p q (row none) (fun j=>row (some j)) x y j:ℂ) := by
  simp only [anchorRatio,physicalRatio,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (hp _ _).ne',Complex.ofReal_ne_zero.mpr (hq _ _).ne']

/-- This is the active comparison at a *target* top height. It accepts real
precomputed suffixes, allows arbitrary zero-dimensional exhausted sources,
and returns the individual pullback/equality for every genuine Kraus branch. -/
theorem occurrence_apex (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (K:PureChannel S T N)
    (he:RowEvents (weightedRows S p) (weightedRows T q) K)
    (y:Y) (hy:0<(T y).dim) (x:X) (hx:0<(S x).dim) (n:N)
    (bound:∀x' (h:0<(S x').dim),gradeFactor p row ap u x'*(S x').top h ≤ gradeFactor q row ap u y*(T y).top hy) :
    let R:=gradeFactor p row ap u x*(S x).top hx
    let O:=gradeFactor q row ap u y*(T y).top hy
    let U:=prefixSpace d u (S x).den (S x).numer ((S x).top hx)
    let V:=prefixSpace d u (T y).den (T y).numer ((T y).top hy)
    (R=O→∀v∈V,(K x y n)ᴴ*ᵥv∈U) ∧
    (R<O→∀v∈V,(K x y n)ᴴ*ᵥv=0) ∧
    (∀j v,v∈V→(K x y n)ᴴ*ᵥ(relative (T y).den j*ᵥv)=
      (physicalRatio p q (row none) (fun j=>row (some j)) x y j:ℂ) •
        (relative (S x).den j*ᵥ((K x y n)ᴴ*ᵥv))) := by
  let Z:=ActiveBranch S N
  let B:=fun z:Z=>(S z.val.1).den
  let K':=fun z:Z=>K z.val.1 y z.val.2
  let P:=fun (z:Z) j=>p (row j) z.val.1
  let Q:=fun j=>q (row j) y
  have hz (j) : ∑z:Z,K' z*scaleFamily (P z) (B z) j*(K' z)ᴴ=scaleFamily Q (T y).den j := by
    simpa only [K',B,P,Q,scaleFamily,OccMemory.denom] using active_row S T p q K he (row j) y
  have hnum : ∑z:Z,K' z*((p ap z.val.1:ℂ) • (S z.val.1).numer)*(K' z)ᴴ=(q ap y:ℂ) • (T y).numer := by
    simpa only [K',OccMemory.apex] using active_row S T p q K he ap y
  have hpos (z:Z) (j) : (B z j).PosDef := by rw [show B z j=(S z.val.1).block (row j) from (S _).denom j];exact (S _).pd _
  have hpos' (j) : ((T y).den j).PosDef := by rw [(T y).denom];exact (T y).pd _
  let z:Z:=⟨(x,n),hx⟩
  have h:=maximal_physical_branch (d:=d) hd u hu hs B (fun z:Z=>(S z.val.1).numer) (T y).den (T y).numer
    hpos hpos' P Q (fun z j=>hp _ _) (fun j=>hq _ _) (fun z:Z=>p ap z.val.1) (q ap y)
    (fun z=>hp _ _) (hq _ _) K' hz hnum (fun z:Z=>(S z.val.1).top z.property) ((T y).top hy)
    (fun z=>(S z.val.1).top_property z.property) ((T y).top_property hy) (fun z=>bound _ z.property) z
  refine ⟨h.1,h.2.1,?_⟩
  intro j v hv
  simpa only [P,Q,z,K',B,physical_gamma p q hp hq x y row j] using h.2.2 j v hv

end Release007.Harmonic
