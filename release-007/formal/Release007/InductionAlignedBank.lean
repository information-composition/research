import Release007.InductionDirectionPacket
/-! Align the possibly different local grade supports by a common genuine
quantum dummy and exactly the complementary tuple of dummies on each local
classical helper. Positivity, true quantum row masses and erosion are exact. -/
noncomputable section
namespace Release007.Graded
open Induction Set
open scoped BigOperators Pointwise
set_option maxHeartbeats 850000
variable {I X Y G J:Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {U:Set G} {C:Finset G}
namespace PacketBank
variable (M:J→Packet P Q a b U C)
abbrev Sh (j:J):={s:G//s∈(M j).B}
abbrev Shifts:=(j:J)→Sh M j
def val (j:J) : Sh M j→G:=Subtype.val
def nu (j:J):Table I (Sh M j):=uniformDummy I (M j).B
def dg:Shifts M→G:=factorGrade (val M)
def rwgt:Table I (Shifts M):=factorTable (nu M)
theorem pos:Positive (rwgt M):=factorTable_pos _ (fun j=>uniformDummy_pos _ (M j).Bpos)
theorem norm:Normalized (rwgt M):=factorTable_norm _ (fun j=>uniformDummy_norm _ (M j).Bpos)
theorem inhab:Nonempty (Shifts M):=⟨fun j=>⟨(M j).Bpos.choose,(M j).Bpos.choose_spec⟩⟩
def Hstar (H:Flags I G):=padFlags H (dg M) (rwgt M) (pos M) (norm M)
def Valid:=erosion U (flagSupport (dg M))
def Common:=C+flagSupport (dg M)
theorem valid_sig (hp:Positive P) (hq:Positive Q) (H:Flags I G) (s:Signatures P Q a b H U):
    Signatures P Q a b (Hstar M H) (Valid M):=s.pad P Q hp hq a b H U _ _ (pos M) (norm M)
theorem Hstar_support (H:Flags I G) (hc:flagSupport H.grade=C):flagSupport (Hstar M H).grade=Common M := by
  unfold Hstar Common;rw [padFlags_support,hc]
theorem Hstar_mass (H:Flags I G) (i:I):gradePoly (Hstar M H).grade (traceTable (Hstar M H) i)=
    gradePoly H.grade (traceTable H i)*gradePoly (dg M) (rwgt M i):=padFlags_trace_poly H _ _ _ _ i

abbrev Outside (k:J):=outside (F:=Sh M) k
abbrev Labels (k:J):=Fin (M k).W.count×Outside M k
def od (k:J):Outside M k→G:=otherGrade (val M) k
def ow (k:J):Table I (Outside M k):=otherTable (nu M) k
theorem ow_pos (k:J):Positive (ow M k):=factorTable_pos (fun j:{v:J//v≠k}=>nu M j.1) (fun j=>uniformDummy_pos _ (M j.1).Bpos)
theorem ow_norm (k:J):Normalized (ow M k):=factorTable_norm (fun j:{v:J//v≠k}=>nu M j.1) (fun j=>uniformDummy_norm _ (M j.1).Bpos)
def g (k:J):Labels M k→G:=extGrade (M k).W.grade (od M k)
def rows (k:J):Table I (Labels M k):=product (M k).W.row (ow M k)
theorem rows_pos (k:J):Positive (rows M k):=product_pos _ _ (M k).W.pos (ow_pos M k)
theorem rows_norm (k:J):Normalized (rows M k):=product_norm _ _ (M k).W.norm (ow_norm M k)
theorem split (k:J):flagSupport (dg M)=(M k).B+flagSupport (od M k):= by
  rw [dg,support_split (val M) k];exact congrArg (·+flagSupport (od M k)) (carrier_support (M k).B)
theorem common_split (k:J):Common M=(C+(M k).B)+flagSupport (od M k):=by rw [Common,split M k,add_assoc]
theorem valid_split (k:J):Valid M=erosion (erosion U (M k).B) (flagSupport (od M k)):=by rw [Valid,split M k,erosion_add]
theorem support (k:J):flagSupport (g M k)=Common M:=by rw [g,support_pair,(M k).support,common_split M k]

theorem window (hp:Positive P) (hq:Positive Q) (k:J):
    Nonempty (LocalWindow P Q a b (g M k) (rows M k) (Valid M) (M k).A (Common M) (M k).O) := by
  rw [common_split M k,valid_split M k]
  exact (M k).Wmap.helper (od M k) (ow M k) hp hq (M k).W.pos (ow_pos M k)

end PacketBank
end Release007.Graded
#print axioms Release007.Graded.PacketBank.window