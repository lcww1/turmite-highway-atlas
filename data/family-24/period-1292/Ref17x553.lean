import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x553 240 0x1001101200000000100000100200300400500000100000000100000100200300000100000100200300000000100000000100000000100000100000100000100000000000100000100000000000000000100200000000000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 19354
#last_grid gridRef17x553 runRef17x553

namespace Ref17x553
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 189, 190, 191, 193, 195, 196, 197, 199, 201, 203, 205, 206, 208, 209, 211, 212, 216, 218, 222, 224, 225, 227, 233, 235, 236]
def split : Second.Split 15 := ⟨2,6,9,10,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1001101200000000100000100200300400500000100000000100000100200300000100000100200300000000100000000100000000100000100000100000100000000000100000100000000000000000100200000000000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 189, 190, 191, 193, 195, 196, 197, 199, 201, 203, 205, 206, 208, 209, 211, 212, 216, 218, 222, 224, 225, 227, 233, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 189, 190, 191, 193, 195, 196, 197, 199, 201, 203, 205, 206, 208, 209, 211, 212, 216, 218, 222, 224, 225, 227, 233, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 19354 (start 22) gridRef17x553 := runRef17x553

theorem grid : Lift.gate 240 13 22 frame split 129757
    (Carrier.stop 240 schedule gridRef17x553) = true := by decide +kernel

theorem entered : Lift.Entry rule 129757 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,43,55⟩ 239 22 129757
    (Carrier.stop 240 schedule gridRef17x553) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 129757 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 129757 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 189, 190, 191, 193, 195, 196, 197, 199, 201, 203, 205, 206, 208, 209, 211, 212, 216, 218, 222, 224, 225, 227, 233, 235, 236]

theorem transferred : RawEntry witness split 129757 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 129757 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 129757 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=129757) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (129757+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=129757) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 129757 frame ∧
      Highway (fun i => orbit v (129757+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x553
