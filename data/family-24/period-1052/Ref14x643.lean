import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x643 225 0xd00e00f00000000100000000000000000100000100000000100200300400500600700800000100000000000100200000100000000100200300000100000000000000000100000100200000000100200300400000000000100000100000000100200300400000000100000100200000100000000100000000100200300400000000000100200000000100200000100000000100200000000100000100200000000000000000100200000100200000100200300000100000000100200000000100200000000000000000100000100000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 11503
#last_grid gridRef14x643 runRef14x643

namespace Ref14x643
def rule := Lift.literal 224 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 89, 91, 92, 93, 94, 95, 98, 99, 102, 103, 105, 109, 112, 115, 116, 117, 118, 119, 122, 124, 125, 128, 129, 131, 134, 135, 138, 139, 140, 145, 146, 148, 149, 151, 154, 156, 157, 162, 163, 165, 167, 168, 169, 174, 175, 178, 180, 181, 182, 183, 184, 186, 190, 191, 193, 196, 197, 198, 200, 209, 210, 212, 214, 215, 216, 217, 218, 220, 221]
def split : Second.Split 12 := ⟨5,5,6,4,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f00000000100000000000000000100000100000000100200300400500600700800000100000000000100200000100000000100200300000100000000000000000100000100200000000100200300400000000000100000100000000100200300400000000100000100200000100000000100000000100200300400000000000100200000000100200000100000000100200000000100000100200000000000000000100200000100200000100200300000100000000100200000000100200000000000000000100000100000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 89, 91, 92, 93, 94, 95, 98, 99, 102, 103, 105, 109, 112, 115, 116, 117, 118, 119, 122, 124, 125, 128, 129, 131, 134, 135, 138, 139, 140, 145, 146, 148, 149, 151, 154, 156, 157, 162, 163, 165, 167, 168, 169, 174, 175, 178, 180, 181, 182, 183, 184, 186, 190, 191, 193, 196, 197, 198, 200, 209, 210, 212, 214, 215, 216, 217, 218, 220, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=224) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 89, 91, 92, 93, 94, 95, 98, 99, 102, 103, 105, 109, 112, 115, 116, 117, 118, 119, 122, 124, 125, 128, 129, 131, 134, 135, 138, 139, 140, 145, 146, 148, 149, 151, 154, 156, 157, 162, 163, 165, 167, 168, 169, 174, 175, 178, 180, 181, 182, 183, 184, 186, 190, 191, 193, 196, 197, 198, 200, 209, 210, 212, 214, 215, 216, 217, 218, 220, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 11503 (start 23) gridRef14x643 := runRef14x643

theorem grid : Lift.gate 225 13 23 frame split 78127
    (Carrier.stop 225 schedule gridRef14x643) = true := by decide +kernel

theorem entered : Lift.Entry rule 78127 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,48,38⟩ 224 23 78127
    (Carrier.stop 225 schedule gridRef14x643) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78127 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78127 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 89, 91, 92, 93, 94, 95, 98, 99, 102, 103, 105, 109, 112, 115, 116, 117, 118, 119, 122, 124, 125, 128, 129, 131, 134, 135, 138, 139, 140, 145, 146, 148, 149, 151, 154, 156, 157, 162, 163, 165, 167, 168, 169, 174, 175, 178, 180, 181, 182, 183, 184, 186, 190, 191, 193, 196, 197, 198, 200, 209, 210, 212, 214, 215, 216, 217, 218, 220, 221]

theorem transferred : RawEntry witness split 78127 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78127 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78127 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=78127) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78127+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=78127) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78127 frame ∧
      Highway (fun i => orbit v (78127+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x643
