import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x189 201 0xd00e00f00000000100000100000000000000000000000100200000100200300400000000100200300400500600700000100200300400000000100200300000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 5115
#last_grid gridRef14x189 runRef14x189

namespace Ref14x189
def rule := Lift.literal 200 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 191, 192, 194, 196, 197]
def split : Second.Split 12 := ⟨1,3,7,8,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f00000000100000100000000000000000000000100200000100200300400000000100200300400500600700000100200300400000000100200300000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 191, 192, 194, 196, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=200) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 191, 192, 194, 196, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 5115 (start 17) gridRef14x189 := runRef14x189

theorem grid : Lift.gate 201 13 17 frame split 38339
    (Carrier.stop 201 schedule gridRef14x189) = true := by decide +kernel

theorem entered : Lift.Entry rule 38339 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,35,31⟩ 200 17 38339
    (Carrier.stop 201 schedule gridRef14x189) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38339 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38339 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 191, 192, 194, 196, 197]

theorem transferred : RawEntry witness split 38339 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38339 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38339 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38339) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38339+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38339) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38339 frame ∧
      Highway (fun i => orbit v (38339+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x189
