import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x456 137 0xd00000000100000100200300400000000000000100000000000000000000000100000100200000100200300400000100000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 2715
#last_grid gridRef14x456 runRef14x456

namespace Ref14x456
def rule := Lift.literal 136 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 132, 134, 135]
def split : Second.Split 12 := ⟨3,2,1,6,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00000000100000100200300400000000000000100000000000000000000000100000100200000100200300400000100000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 132, 134, 135]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=136) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 132, 134, 135]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 2715 (start 20) gridRef14x456 := runRef14x456

theorem grid : Lift.gate 137 13 20 frame split 27571
    (Carrier.stop 137 schedule gridRef14x456) = true := by decide +kernel

theorem entered : Lift.Entry rule 27571 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,30,27⟩ 136 20 27571
    (Carrier.stop 137 schedule gridRef14x456) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27571 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27571 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 135 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 132, 134, 135]

theorem transferred : RawEntry witness split 27571 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27571 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27571 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=27571) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27571+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=27571) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27571 frame ∧
      Highway (fun i => orbit v (27571+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x456
