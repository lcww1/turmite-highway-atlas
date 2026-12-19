import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x530 210 0xd00e00000100200000000100000100200300400000100200300000100200000100200300000000000100000100200000100200300400500600000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 29 "" 16384 21814
#last_grid gridRef14x530 runRef14x530

namespace Ref14x530
def rule := Lift.literal 209 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 181, 183, 184, 185, 189, 192, 196, 201, 203, 204, 207]
def split : Second.Split 12 := ⟨6,3,2,3,7,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-8),.south⟩
def schedule := 0xd00e00000100200000000100000100200300400000100200300000100200000100200300000000000100000100200000100200300400500600000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 181, 183, 184, 185, 189, 192, 196, 201, 203, 204, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 181, 183, 184, 185, 189, 192, 196, 201, 203, 204, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 21814 (start 29) gridRef14x530 := runRef14x530

theorem grid : Lift.gate 210 45 29 frame split 133413
    (Carrier.stop 210 schedule gridRef14x530) = true := by decide +kernel

theorem entered : Lift.Entry rule 133413 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-41,44,72⟩ 209 29 133413
    (Carrier.stop 210 schedule gridRef14x530) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 133413 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 133413 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 181, 183, 184, 185, 189, 192, 196, 201, 203, 204, 207]

theorem transferred : RawEntry witness split 133413 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 133413 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 133413 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=133413) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (133413+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=133413) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 133413 frame ∧
      Highway (fun i => orbit v (133413+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x530
