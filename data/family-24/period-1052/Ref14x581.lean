import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x581 239 0xd00e00f01000000000100000100200000000100200000000000000000100200300400000100200300000000100000000000100000100000000100200000100200300400500000000000000100000000000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 9999
#last_grid gridRef14x581 runRef14x581

namespace Ref14x581
def rule := Lift.literal 238 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 192, 198, 201, 202, 204, 206, 207, 208, 210, 211, 215, 220, 221, 222, 223, 224, 227, 228, 231, 233, 234]
def split : Second.Split 12 := ⟨5,10,3,4,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xd00e00f01000000000100000100200000000100200000000000000000100200300400000100200300000000100000000000100000100000000100200000100200300400500000000000000100000000000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 192, 198, 201, 202, 204, 206, 207, 208, 210, 211, 215, 220, 221, 222, 223, 224, 227, 228, 231, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=238) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 192, 198, 201, 202, 204, 206, 207, 208, 210, 211, 215, 220, 221, 222, 223, 224, 227, 228, 231, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 9999 (start 22) gridRef14x581 := runRef14x581

theorem grid : Lift.gate 239 13 22 frame split 73035
    (Carrier.stop 239 schedule gridRef14x581) = true := by decide +kernel

theorem entered : Lift.Entry rule 73035 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,42,39⟩ 238 22 73035
    (Carrier.stop 239 schedule gridRef14x581) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73035 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73035 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 192, 198, 201, 202, 204, 206, 207, 208, 210, 211, 215, 220, 221, 222, 223, 224, 227, 228, 231, 233, 234]

theorem transferred : RawEntry witness split 73035 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73035 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73035 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=73035) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73035+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=73035) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73035 frame ∧
      Highway (fun i => orbit v (73035+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x581
