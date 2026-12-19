import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x319 201 0xd00000100000000100200300000100000000100200000100200300000000100200000100200000000100200000000100200300000100000000100200300000000000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 4912
#last_grid gridRef14x319 runRef14x319

namespace Ref14x319
def rule := Lift.literal 200 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 163, 164, 166, 170, 171, 174, 175, 178, 181, 182, 186, 189, 190, 192, 196, 197, 199]
def split : Second.Split 12 := ⟨7,8,5,2,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00000100000000100200300000100000000100200000100200300000000100200000100200000000100200000000100200300000100000000100200300000000000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 163, 164, 166, 170, 171, 174, 175, 178, 181, 182, 186, 189, 190, 192, 196, 197, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=200) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 163, 164, 166, 170, 171, 174, 175, 178, 181, 182, 186, 189, 190, 192, 196, 197, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 4912 (start 16) gridRef14x319 := runRef14x319

theorem grid : Lift.gate 201 13 16 frame split 36125
    (Carrier.stop 201 schedule gridRef14x319) = true := by decide +kernel

theorem entered : Lift.Entry rule 36125 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,32,32⟩ 200 16 36125
    (Carrier.stop 201 schedule gridRef14x319) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36125 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36125 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 163, 164, 166, 170, 171, 174, 175, 178, 181, 182, 186, 189, 190, 192, 196, 197, 199]

theorem transferred : RawEntry witness split 36125 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36125 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36125 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36125) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36125+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36125) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36125 frame ∧
      Highway (fun i => orbit v (36125+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x319
