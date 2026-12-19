import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x405 185 0xd00e00000000100000000100200300400500000000100200300000100200000000000000000000100200000100000000100200300000100200000000100000000000100200000100200000100000000100200000000000000000000100200000100000000100200000000000100200000100200300000100000000100200000100000000000000000100200300000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 7805
#last_grid gridRef14x405 runRef14x405

namespace Ref14x405
def rule := Lift.literal 184 [12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 163, 164, 167, 171, 172, 178, 179, 181, 182]
def split : Second.Split 12 := ⟨2,9,2,7,1,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-15),.south⟩
def schedule := 0xd00e00000000100000000100200300400500000000100200300000100200000000000000000000100200000100000000100200300000100200000000100000000000100200000100200000100000000100200000000000000000000100200000100000000100200000000000100200000100200300000100000000100200000100000000000000000100200300000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 163, 164, 167, 171, 172, 178, 179, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=184) (rs:=[12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 163, 164, 167, 171, 172, 178, 179, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 7805 (start 22) gridRef14x405 := runRef14x405

theorem grid : Lift.gate 185 13 22 frame split 67367
    (Carrier.stop 185 schedule gridRef14x405) = true := by decide +kernel

theorem entered : Lift.Entry rule 67367 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,46,35⟩ 184 22 67367
    (Carrier.stop 185 schedule gridRef14x405) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67367 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67367 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [12, 26, 40, 54, 68, 85, 90, 94, 95, 96, 97, 98, 100, 103, 104, 106, 110, 113, 114, 115, 118, 119, 121, 124, 125, 126, 127, 128, 129, 132, 133, 135, 138, 141, 142, 143, 145, 146, 149, 153, 154, 156, 159, 160, 161, 162, 163, 164, 167, 171, 172, 178, 179, 181, 182]

theorem transferred : RawEntry witness split 67367 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67367 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67367 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=67367) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67367+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=67367) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67367 frame ∧
      Highway (fun i => orbit v (67367+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x405
