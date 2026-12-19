import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1177 233 0x1000000100000000100200000000100000000000000100200000100000100000100000100200300400500000100000100000000000100000000100000000000100200300000000100000100000100200000100000000000100200300000000100200300400500600700800000000100200300400000100200300400000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 9991
#last_grid gridRef17x1177 runRef17x1177

namespace Ref17x1177
def rule := Lift.literal 232 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 160, 161, 170, 171, 175, 176, 177, 179, 182, 184, 186, 187, 191, 192, 193, 195, 196, 198, 199, 200, 202, 204, 210, 212, 214, 216, 219, 220, 221, 222, 224, 225, 228, 229, 231]
def split : Second.Split 15 := ⟨7,10,6,5,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000100000000100200000000100000000000000100200000100000100000100000100200300400500000100000100000000000100000000100000000000100200300000000100000100000100200000100000000000100200300000000100200300400500600700800000000100200300400000100200300400000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 160, 161, 170, 171, 175, 176, 177, 179, 182, 184, 186, 187, 191, 192, 193, 195, 196, 198, 199, 200, 202, 204, 210, 212, 214, 216, 219, 220, 221, 222, 224, 225, 228, 229, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=232) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 160, 161, 170, 171, 175, 176, 177, 179, 182, 184, 186, 187, 191, 192, 193, 195, 196, 198, 199, 200, 202, 204, 210, 212, 214, 216, 219, 220, 221, 222, 224, 225, 228, 229, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 9991 (start 19) gridRef17x1177 := runRef17x1177

theorem grid : Lift.gate 233 13 19 frame split 82939
    (Carrier.stop 233 schedule gridRef17x1177) = true := by decide +kernel

theorem entered : Lift.Entry rule 82939 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,39,48⟩ 232 19 82939
    (Carrier.stop 233 schedule gridRef17x1177) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82939 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82939 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 160, 161, 170, 171, 175, 176, 177, 179, 182, 184, 186, 187, 191, 192, 193, 195, 196, 198, 199, 200, 202, 204, 210, 212, 214, 216, 219, 220, 221, 222, 224, 225, 228, 229, 231]

theorem transferred : RawEntry witness split 82939 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82939 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82939 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=82939) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82939+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=82939) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82939 frame ∧
      Highway (fun i => orbit v (82939+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1177
