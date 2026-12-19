import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x140 171 0xd00e00000100000100200300000100200300000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 5008
#last_grid gridRef14x140 runRef14x140

namespace Ref14x140
def rule := Lift.literal 170 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 162, 166, 168]
def split : Second.Split 12 := ⟨0,10,10,9,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-16),.south⟩
def schedule := 0xd00e00000100000100200300000100200300000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 162, 166, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=170) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 162, 166, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 5008 (start 22) gridRef14x140 := runRef14x140

theorem grid : Lift.gate 171 13 22 frame split 49829
    (Carrier.stop 171 schedule gridRef14x140) = true := by decide +kernel

theorem entered : Lift.Entry rule 49829 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,40,40⟩ 170 22 49829
    (Carrier.stop 171 schedule gridRef14x140) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49829 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49829 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 162, 166, 168]

theorem transferred : RawEntry witness split 49829 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49829 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49829 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=49829) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49829+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=49829) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49829 frame ∧
      Highway (fun i => orbit v (49829+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x140
