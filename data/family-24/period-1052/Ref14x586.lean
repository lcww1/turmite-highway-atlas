import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x586 200 0xd00e00f01000000000000000000000100200000000000100200000000100200000000000000000000000000100200000000100000000000000000000000000100000000000000000100000000000000100200300400500000000000100200000000100000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 8651
#last_grid gridRef14x586 runRef14x586

namespace Ref14x586
def rule := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 168, 171, 172, 173, 174, 175, 176, 177, 178, 181, 182, 185, 186, 187, 190, 191, 192, 193, 194, 195]
def split : Second.Split 12 := ⟨4,1,1,5,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xd00e00f01000000000000000000000100200000000000100200000000100200000000000000000000000000100200000000100000000000000000000000000100000000000000000100000000000000100200300400500000000000100200000000100000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 168, 171, 172, 173, 174, 175, 176, 177, 178, 181, 182, 185, 186, 187, 190, 191, 192, 193, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 168, 171, 172, 173, 174, 175, 176, 177, 178, 181, 182, 185, 186, 187, 190, 191, 192, 193, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 8651 (start 17) gridRef14x586 := runRef14x586

theorem grid : Lift.gate 200 19 17 frame split 69320
    (Carrier.stop 200 schedule gridRef14x586) = true := by decide +kernel

theorem entered : Lift.Entry rule 69320 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,39,41⟩ 199 17 69320
    (Carrier.stop 200 schedule gridRef14x586) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69320 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69320 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 168, 171, 172, 173, 174, 175, 176, 177, 178, 181, 182, 185, 186, 187, 190, 191, 192, 193, 194, 195]

theorem transferred : RawEntry witness split 69320 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69320 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69320 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=69320) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69320+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=69320) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69320 frame ∧
      Highway (fun i => orbit v (69320+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x586
