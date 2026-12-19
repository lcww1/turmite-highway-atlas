import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x650 167 0xd00000100000100200300000100200300400000100200300400500600700000000100200300000100200000100200000100200000000100000000000100000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2391
#last_grid gridRef14x650 runRef14x650

namespace Ref14x650
def rule := Lift.literal 166 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 135, 138, 141, 145, 146, 154, 159, 163, 165]
def split : Second.Split 12 := ⟨5,4,12,4,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000100000100200300000100200300400000100200300400500600700000000100200300000100200000100200000100200000000100000000000100000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 135, 138, 141, 145, 146, 154, 159, 163, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=166) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 135, 138, 141, 145, 146, 154, 159, 163, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 2391 (start 11) gridRef14x650 := runRef14x650

theorem grid : Lift.gate 167 16 11 frame split 27111
    (Carrier.stop 167 schedule gridRef14x650) = true := by decide +kernel

theorem entered : Lift.Entry rule 27111 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-23,30,31⟩ 166 11 27111
    (Carrier.stop 167 schedule gridRef14x650) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27111 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27111 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 135, 138, 141, 145, 146, 154, 159, 163, 165]

theorem transferred : RawEntry witness split 27111 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27111 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27111 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=27111) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27111+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=27111) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27111 frame ∧
      Highway (fun i => orbit v (27111+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x650
