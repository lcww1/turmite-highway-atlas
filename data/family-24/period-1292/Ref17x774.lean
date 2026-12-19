import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x774 240 0x1001101201300000100000000100200300400000100200300400000100000100200300000000100200000000000100200300000100000000100000000000100000100000000100000000000100200300000100000000000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 17256
#last_grid gridRef17x774 runRef17x774

namespace Ref17x774
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 186, 190, 191, 192, 194, 195, 197, 199, 200, 201, 203, 204, 206, 210, 211, 212, 215, 216, 220, 222, 227, 232, 233, 235]
def split : Second.Split 15 := ⟨9,7,9,3,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001101201300000100000000100200300400000100200300400000100000100200300000000100200000000000100200300000100000000100000000000100000100000000100000000000100200300000100000000000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 186, 190, 191, 192, 194, 195, 197, 199, 200, 201, 203, 204, 206, 210, 211, 212, 215, 216, 220, 222, 227, 232, 233, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 186, 190, 191, 192, 194, 195, 197, 199, 200, 201, 203, 204, 206, 210, 211, 212, 215, 216, 220, 222, 227, 232, 233, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 17256 (start 25) gridRef17x774 := runRef17x774

theorem grid : Lift.gate 240 13 25 frame split 127633
    (Carrier.stop 240 schedule gridRef17x774) = true := by decide +kernel

theorem entered : Lift.Entry rule 127633 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,49,54⟩ 239 25 127633
    (Carrier.stop 240 schedule gridRef17x774) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 127633 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 127633 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 186, 190, 191, 192, 194, 195, 197, 199, 200, 201, 203, 204, 206, 210, 211, 212, 215, 216, 220, 222, 227, 232, 233, 235]

theorem transferred : RawEntry witness split 127633 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 127633 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 127633 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=127633) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (127633+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=127633) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 127633 frame ∧
      Highway (fun i => orbit v (127633+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x774
