import Release007.HarmonicRawTensor
/-! # Positive classical table algebra with literal outcome relabeling and exact stochastic conversion -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw
variable {I:Type}
structure Experiment (I:Type) where
  letters : Type
  finite : Fintype letters
  law : Table I letters
attribute [instance] Experiment.finite

namespace Experiment
def one : Experiment I:=⟨Unit,inferInstance,fun _ _=>1⟩
def zero : Experiment I:=⟨Empty,inferInstance,fun _ x=>nomatch x⟩
def plus (A B:Experiment I):Experiment I:=⟨A.letters⊕B.letters,inferInstance,fun i=>Sum.elim (A.law i) (B.law i)⟩
def times (A B:Experiment I):Experiment I:=⟨A.letters×B.letters,inferInstance,product A.law B.law⟩
def power (A:Experiment I) (n:ℕ):Experiment I:=⟨Copies A.letters n,inferInstance,tensor A.law n⟩
structure Iso (A B:Experiment I) where
  e : A.letters≃B.letters
  row : ∀i x,A.law i x=B.law i (e x)
namespace Iso
def refl (A:Experiment I):Iso A A:=⟨Equiv.refl _,fun _ _=>rfl⟩
def trans {A B C:Experiment I} (u:Iso A B) (v:Iso B C):Iso A C:=
  ⟨u.e.trans v.e,fun i x=>(u.row i x).trans (v.row i _)⟩
def symm {A B:Experiment I} (u:Iso A B):Iso B A:=
  ⟨u.e.symm,fun i y=>by simpa using (u.row i (u.e.symm y)).symm⟩
def plus {A B C D:Experiment I} (u:Iso A B) (v:Iso C D):Iso (A.plus C) (B.plus D) :=
  ⟨u.e.sumCongr v.e,by rintro i (x|y);exact u.row i x;exact v.row i y⟩
def times {A B C D:Experiment I} (u:Iso A B) (v:Iso C D):Iso (A.times C) (B.times D):=
  ⟨u.e.prodCongr v.e,fun i x=>congrArg₂ (·*·) (u.row i x.1) (v.row i x.2)⟩
end Iso
def mulComm (A B:Experiment I):Iso (A.times B) (B.times A):=⟨Equiv.prodComm _ _,fun i x=>mul_comm _ _⟩
def frontSwap (A B C:Experiment I):Iso (A.times (B.times C)) (B.times (A.times C)):=by
  refine ⟨(Equiv.prodAssoc _ _ _).symm |>.trans (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)),?_⟩
  exact fun i z=>mul_left_comm _ _ _
def distribute (A B C:Experiment I):Iso (A.times (B.plus C)) ((A.times B).plus (A.times C)) :=
  ⟨Equiv.prodSumDistrib _ _ _,by rintro i ⟨x,y|z⟩ <;> rfl⟩
def plusSwap (A B C:Experiment I):Iso (A.plus (B.plus C)) (B.plus (A.plus C)):=by
  refine ⟨(Equiv.sumAssoc _ _ _).symm |>.trans (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)),?_⟩
  rintro i (x|y|z) <;> rfl
def addZero (A:Experiment I):Iso A (A.plus zero):=
  ⟨(Equiv.sumEmpty A.letters Empty).symm,fun _ _=>rfl⟩

def Markov (A B:Experiment I):Prop:=∃K:A.letters→B.letters→ℝ,Stochastic K ∧ Converts A.law B.law K

theorem Markov.transport {A B C D:Experiment I} (h:Markov A B) (u:Iso C A) (v:Iso D B):Markov C D:=by
  obtain ⟨K,hs,he⟩:=h
  let L x y:=K (u.e x) (v.e y)
  refine ⟨L,⟨fun x y=>hs.1 _ _,fun x=>(v.e.sum_comp (K (u.e x))).trans (hs.2 _)⟩,?_⟩
  intro i y
  change ∑x,C.law i x*K (u.e x) (v.e y)=_
  simp_rw [u.row i]
  exact (u.e.sum_comp (fun x=>A.law i x*K x (v.e y))).trans ((he i _).trans (v.row i y).symm)

theorem Markov.plus_identity {A B:Experiment I} (h:Markov A B) (C:Experiment I):Markov (A.plus C) (B.plus C):=by
  classical
  obtain ⟨K,hs,he⟩:=h
  let L:(A.letters⊕C.letters)→(B.letters⊕C.letters)→ℝ
    | .inl x,.inl y=>K x y
    | .inr x,.inr y=>if x=y then 1 else 0
    | _,_=>0
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · rintro (x|x) (y|y)
    · exact hs.1 x y
    · exact le_rfl
    · exact le_rfl
    · change 0 ≤ (if x=y then (1:ℝ) else 0)
      split <;> norm_num
  · rintro (x|x) <;> change (∑y:B.letters⊕C.letters,L _ y)=1 <;> rw [Fintype.sum_sum_type]
    · simp [L,hs.2]
    · simp [L]
  · rintro i (y|y) <;> change (∑x:A.letters⊕C.letters,_*L x _)=_ <;> rw [Fintype.sum_sum_type]
    · simpa [L,Experiment.plus] using he i y
    · simp [L,Experiment.plus,mul_ite]

end Experiment
end Release007.StrictRaw

