import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x183 231 0xd00000000100200000100000100000100000100000000100200000100200300000100200000100200300400000100000000000100000000000000100200000000000000000100200300400500600700000100200000100200300000000100000100200000000000100200000000000100000100200000100200000000000100200000100200300400000000100200000000000100000100200300000000100000000000100200300400500000100000100000100200300000000000100200300400000000000000100200300000100000000100200000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 27 "" 16384 17717
#last_grid gridRef14x183 runRef14x183

namespace Ref14x183
def rule := Lift.literal 230 [12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 199, 201, 206, 209, 213, 216, 217, 219, 221, 223, 225, 228, 229]
def split : Second.Split 12 := ⟨8,7,11,1,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-21),.south⟩
def schedule := 0xd00000000100200000100000100000100000100000000100200000100200300000100200000100200300400000100000000000100000000000000100200000000000000000100200300400500600700000100200000100200300000000100000100200000000000100200000000000100000100200000100200000000000100200000100200300400000000100200000000000100000100200300000000100000000000100200300400500000100000100000100200300000000000100200300400000000000000100200300000100000000100200000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 199, 201, 206, 209, 213, 216, 217, 219, 221, 223, 225, 228, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=230) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 199, 201, 206, 209, 213, 216, 217, 219, 221, 223, 225, 228, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 17717 (start 27) gridRef14x183 := runRef14x183

theorem grid : Lift.gate 231 20 27 frame split 121787
    (Carrier.stop 231 schedule gridRef14x183) = true := by decide +kernel

theorem entered : Lift.Entry rule 121787 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-29,47,59⟩ 230 27 121787
    (Carrier.stop 231 schedule gridRef14x183) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 121787 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 121787 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 185, 186, 187, 188, 189, 192, 193, 194, 195, 197, 198, 199, 201, 206, 209, 213, 216, 217, 219, 221, 223, 225, 228, 229]

theorem transferred : RawEntry witness split 121787 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 121787 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 121787 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=121787) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (121787+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=121787) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 121787 frame ∧
      Highway (fun i => orbit v (121787+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x183
