import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1049 249 0x1001101201301401500000100000000100000100200000000000000000100000000100200000100000100200300400000000000000000000100200300400000000000000100200300400000000000100200300400500600700000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 29 "" 16384 19261
#last_grid gridRef17x1049 runRef17x1049

namespace Ref17x1049
def rule := Lift.literal 248 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 197, 198, 199, 204, 205, 206, 207, 212, 213, 214, 215, 216, 217, 222, 224, 227, 228, 230, 231, 232, 233, 234, 237, 239, 240, 242]
def split : Second.Split 15 := ⟨8,4,6,4,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001101201301401500000100000000100000100200000000000000000100000000100200000100000100200300400000000000000000000100200300400000000000000100200300400000000000100200300400500600700000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 249 schedule :=
  Lift.checked (k:=248) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 197, 198, 199, 204, 205, 206, 207, 212, 213, 214, 215, 216, 217, 222, 224, 227, 228, 230, 231, 232, 233, 234, 237, 239, 240, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=248) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 197, 198, 199, 204, 205, 206, 207, 212, 213, 214, 215, 216, 217, 222, 224, 227, 228, 230, 231, 232, 233, 234, 237, 239, 240, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 249 schedule 19261 (start 29) gridRef17x1049 := runRef17x1049

theorem grid : Lift.gate 249 13 29 frame split 128879
    (Carrier.stop 249 schedule gridRef17x1049) = true := by decide +kernel

theorem entered : Lift.Entry rule 128879 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-20,55,49⟩ 248 29 128879
    (Carrier.stop 249 schedule gridRef17x1049) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 128879 ≤ 248 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 128879 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 197, 198, 199, 204, 205, 206, 207, 212, 213, 214, 215, 216, 217, 222, 224, 227, 228, 230, 231, 232, 233, 234, 237, 239, 240, 242]

theorem transferred : RawEntry witness split 128879 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 128879 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 128879 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=128879) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (128879+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=128879) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 248 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 128879 frame ∧
      Highway (fun i => orbit v (128879+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=248) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1049
