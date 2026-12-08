import Release007.HarmonicMetricSector
import Release007.HarmonicSliceKeys
/-! # Biorthogonal splitting of a sparse physical Kraus branch (not a measurement) -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic

/-- In physical coordinates the embeddings need not be mutually orthogonal.
Only each iso individually is Euclidean; its readings form a joint resolution. -/
structure SplitFrames (D:Type) [Fintype D] [DecidableEq D] where
  idx : Type
  [finiteIdx : Fintype idx]
  coord : idx→Type
  [finiteCoord : ∀a,Fintype (coord a)]
  [decCoord : ∀a,DecidableEq (coord a)]
  embed : (a:idx)→Matrix D (coord a) ℂ
  read : (a:idx)→Matrix (coord a) D ℂ
  iso : ∀a,(embed a)ᴴ*embed a=1
  resolve : ∑a,embed a*read a=1

attribute [instance] SplitFrames.finiteIdx SplitFrames.finiteCoord SplitFrames.decCoord
variable {D E:Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

def SplitFrames.coef (U:SplitFrames D) (V:SplitFrames E) (K:Matrix E D ℂ) (a:U.idx) (b:V.idx) :=
  V.read b*K*U.embed a

theorem SplitFrames.column_embedding (U:SplitFrames D) (V:SplitFrames E) (K:Matrix E D ℂ) (a:U.idx) :
    ∑b,V.embed b*(U.coef V K a b)=K*U.embed a := by
  calc
    _ = (∑b,V.embed b*V.read b)*(K*U.embed a) := by simp only [Matrix.sum_mul,SplitFrames.coef,Matrix.mul_assoc]
    _ = _ := by rw [V.resolve,Matrix.one_mul]

theorem SplitFrames.row_reading (U:SplitFrames D) (V:SplitFrames E) (K:Matrix E D ℂ) (b:V.idx) :
    ∑a,U.coef V K a b*U.read a=V.read b*K := by
  calc
    _ = (V.read b*K)*(∑a,U.embed a*U.read a) := by simp only [Matrix.mul_sum,SplitFrames.coef,Matrix.mul_assoc]
    _ = _ := by rw [U.resolve,Matrix.mul_one]

/-- Each original source column and target row has at most one raw successor
or predecessor *per original branch*. This is the exact required sparsity;
no orthogonality of the physical embeddings is asserted. -/
def Routing (U:SplitFrames D) (V:SplitFrames E) (K:Matrix E D ℂ) : Prop :=
  (∀a b c,U.coef V K a b≠0→U.coef V K a c≠0→b=c) ∧
  (∀b a c,U.coef V K a b≠0→U.coef V K c b≠0→a=c)

theorem sparse_column_gram (U:SplitFrames D) (V:SplitFrames E) (K:Matrix E D ℂ)
    (h:Routing U V K) (a:U.idx) :
    ∑b,(U.coef V K a b)ᴴ*U.coef V K a b=(K*U.embed a)ᴴ*(K*U.embed a) := by
  classical
  rw [←U.column_embedding V K a]
  by_cases ex:∃b,U.coef V K a b≠0
  · obtain ⟨b,hb⟩:=ex
    have hz (k) (hk:k≠b):U.coef V K a k=0:=not_ne_iff.mp (fun h' => hk (h.1 a k b h' hb))
    have hg : ∑k,(U.coef V K a k)ᴴ*U.coef V K a k=(U.coef V K a b)ᴴ*U.coef V K a b :=
      Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun k _ hk => by rw [hz k hk,Matrix.mul_zero])
    have he : ∑k,V.embed k*U.coef V K a k=V.embed b*U.coef V K a b :=
      Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun k _ hk => by rw [hz k hk,Matrix.mul_zero])
    rw [hg,he,Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (V.embed b)ᴴ (V.embed b),V.iso,Matrix.one_mul]
  · push_neg at ex
    simp only [ex,Matrix.mul_zero,Finset.sum_const_zero,Matrix.zero_mul]

theorem sparse_row_state (U:SplitFrames D) (V:SplitFrames E) (K:Matrix E D ℂ)
    (h:Routing U V K) (b:V.idx) (H:Operator D) :
    ∑a,U.coef V K a b*(U.read a*H*(U.read a)ᴴ)*(U.coef V K a b)ᴴ=
      (V.read b*K)*H*(V.read b*K)ᴴ := by
  classical
  rw [←U.row_reading V K b]
  by_cases ex:∃a,U.coef V K a b≠0
  · obtain ⟨a,ha⟩:=ex
    have hz (k) (hk:k≠a):U.coef V K k b=0:=not_ne_iff.mp (fun h' => hk (h.2 b k a h' ha))
    have hg : ∑k,U.coef V K k b*(U.read k*H*(U.read k)ᴴ)*(U.coef V K k b)ᴴ=
        U.coef V K a b*(U.read a*H*(U.read a)ᴴ)*(U.coef V K a b)ᴴ :=
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun k _ hk => by rw [hz k hk,Matrix.zero_mul,Matrix.zero_mul])
    have he : ∑k,U.coef V K k b*U.read k=U.coef V K a b*U.read a :=
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun k _ hk => by rw [hz k hk,Matrix.zero_mul])
    rw [hg,he];simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  · push_neg at ex
    simp only [ex,Matrix.zero_mul,Finset.sum_const_zero]

end Release007.Harmonic
