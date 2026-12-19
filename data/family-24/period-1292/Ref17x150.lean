import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x150 250 0x1001101201300000000100200300000100200300400000000100200000000100200000000000100000000100000000000100000100200000100200300400500600700000000000100200300000000100000100000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 16378
#last_grid gridRef17x150 runRef17x150

namespace Ref17x150
def rule := Lift.literal 249 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 196, 198, 199, 203, 204, 205, 213, 216, 218, 219, 220, 222, 223, 225, 226, 227, 230, 231, 234, 235, 240, 244, 245]
def split : Second.Split 15 := ⟨12,4,9,0,9,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001101201300000000100200300000100200300400000000100200000000100200000000000100000000100000000000100000100200000100200300400500600700000000000100200300000000100000100000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 196, 198, 199, 203, 204, 205, 213, 216, 218, 219, 220, 222, 223, 225, 226, 227, 230, 231, 234, 235, 240, 244, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=249) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 196, 198, 199, 203, 204, 205, 213, 216, 218, 219, 220, 222, 223, 225, 226, 227, 230, 231, 234, 235, 240, 244, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 16378 (start 20) gridRef17x150 := runRef17x150

theorem grid : Lift.gate 250 13 20 frame split 131225
    (Carrier.stop 250 schedule gridRef17x150) = true := by decide +kernel

theorem entered : Lift.Entry rule 131225 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,46,58⟩ 249 20 131225
    (Carrier.stop 250 schedule gridRef17x150) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 131225 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 131225 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 196, 198, 199, 203, 204, 205, 213, 216, 218, 219, 220, 222, 223, 225, 226, 227, 230, 231, 234, 235, 240, 244, 245]

theorem transferred : RawEntry witness split 131225 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 131225 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 131225 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=131225) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (131225+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=131225) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 131225 frame ∧
      Highway (fun i => orbit v (131225+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x150
