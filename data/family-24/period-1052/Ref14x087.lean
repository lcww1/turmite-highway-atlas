import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x087 240 0xd00000100200000100000100200000100000000100200000000000000000100000000000100200300000000000000100200000000100000100200300000100200300000000100000100000000100000100000100000000000100200300000100200300400500000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 10266
#last_grid gridRef14x087 runRef14x087

namespace Ref14x087
def rule := Lift.literal 239 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 177, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 199, 203, 205, 206, 209, 210, 211, 212, 216, 217, 218, 220, 221, 222, 223, 224, 227, 228, 230, 233, 235, 238]
def split : Second.Split 12 := ⟨0,6,9,9,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(31,-1),.east⟩
def schedule := 0xd00000100200000100000100200000100000000100200000000000000000100000000000100200300000000000000100200000000100000100200300000100200300000000100000100000000100000100000100000000000100200300000100200300400500000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 177, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 199, 203, 205, 206, 209, 210, 211, 212, 216, 217, 218, 220, 221, 222, 223, 224, 227, 228, 230, 233, 235, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=239) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 177, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 199, 203, 205, 206, 209, 210, 211, 212, 216, 217, 218, 220, 221, 222, 223, 224, 227, 228, 230, 233, 235, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 10266 (start 26) gridRef14x087 := runRef14x087

theorem grid : Lift.gate 240 28 26 frame split 95098
    (Carrier.stop 240 schedule gridRef14x087) = true := by decide +kernel

theorem entered : Lift.Entry rule 95098 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-17,58,45⟩ 239 26 95098
    (Carrier.stop 240 schedule gridRef14x087) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95098 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95098 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 177, 181, 182, 183, 185, 187, 189, 190, 192, 194, 195, 199, 203, 205, 206, 209, 210, 211, 212, 216, 217, 218, 220, 221, 222, 223, 224, 227, 228, 230, 233, 235, 238]

theorem transferred : RawEntry witness split 95098 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95098 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95098 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95098) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95098+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95098) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95098 frame ∧
      Highway (fun i => orbit v (95098+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x087
