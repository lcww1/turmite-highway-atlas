import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x454 213 0x1000000100200300400500000100200300000000000000100200300000000000100000000100000000100200000100200000100200000000000000000100000100200300400000000000100000100200300400500600000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 9412
#last_grid gridRef17x454 runRef17x454

namespace Ref17x454
def rule := Lift.literal 212 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 162, 164, 165, 166, 171, 173, 174, 175, 176, 177, 180, 183, 186, 187, 189, 190, 192, 193, 194, 198, 199, 200, 201, 205, 211]
def split : Second.Split 15 := ⟨10,13,9,2,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000100200300400500000100200300000000000000100200300000000000100000000100000000100200000100200000100200000000000000000100000100200300400000000000100000100200300400500600000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 162, 164, 165, 166, 171, 173, 174, 175, 176, 177, 180, 183, 186, 187, 189, 190, 192, 193, 194, 198, 199, 200, 201, 205, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=212) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 162, 164, 165, 166, 171, 173, 174, 175, 176, 177, 180, 183, 186, 187, 189, 190, 192, 193, 194, 198, 199, 200, 201, 205, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 9412 (start 19) gridRef17x454 := runRef17x454

theorem grid : Lift.gate 213 13 19 frame split 85161
    (Carrier.stop 213 schedule gridRef17x454) = true := by decide +kernel

theorem entered : Lift.Entry rule 85161 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,43,45⟩ 212 19 85161
    (Carrier.stop 213 schedule gridRef17x454) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85161 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85161 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 162, 164, 165, 166, 171, 173, 174, 175, 176, 177, 180, 183, 186, 187, 189, 190, 192, 193, 194, 198, 199, 200, 201, 205, 211]

theorem transferred : RawEntry witness split 85161 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85161 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85161 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=85161) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85161+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=85161) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85161 frame ∧
      Highway (fun i => orbit v (85161+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x454
