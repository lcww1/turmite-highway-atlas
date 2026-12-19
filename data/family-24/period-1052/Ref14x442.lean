import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x442 170 0xd00e00000000100000100200000100000000100000000100200000000000100200300000100000000100200300400000000100000000100000100000000100200300400000100200300400000100200300000100000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 3517
#last_grid gridRef14x442 runRef14x442

namespace Ref14x442
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 115, 119, 124, 129, 130, 132, 134, 135, 137, 138, 143, 144, 146, 150, 151, 152, 155, 156, 158, 159, 161, 164, 166, 167]
def split : Second.Split 12 := ⟨6,9,12,3,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000100000100200000100000000100000000100200000000000100200300000100000000100200300400000000100000000100000100000000100200300400000100200300400000100200300000100000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 115, 119, 124, 129, 130, 132, 134, 135, 137, 138, 143, 144, 146, 150, 151, 152, 155, 156, 158, 159, 161, 164, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 115, 119, 124, 129, 130, 132, 134, 135, 137, 138, 143, 144, 146, 150, 151, 152, 155, 156, 158, 159, 161, 164, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3517 (start 12) gridRef14x442 := runRef14x442

theorem grid : Lift.gate 170 13 12 frame split 40799
    (Carrier.stop 170 schedule gridRef14x442) = true := by decide +kernel

theorem entered : Lift.Entry rule 40799 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,38,33⟩ 169 12 40799
    (Carrier.stop 170 schedule gridRef14x442) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40799 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40799 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 115, 119, 124, 129, 130, 132, 134, 135, 137, 138, 143, 144, 146, 150, 151, 152, 155, 156, 158, 159, 161, 164, 166, 167]

theorem transferred : RawEntry witness split 40799 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40799 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40799 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=40799) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40799+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=40799) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40799 frame ∧
      Highway (fun i => orbit v (40799+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x442
