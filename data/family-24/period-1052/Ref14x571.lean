import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x571 146 0xd00e00f00000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 2165
#last_grid gridRef14x571 runRef14x571

namespace Ref14x571
def rule := Lift.literal 145 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 112, 114, 115, 117, 118, 119, 120, 121, 123, 127, 129, 130, 132, 133, 135, 140, 141, 142]
def split : Second.Split 12 := ⟨3,10,12,6,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f00000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 112, 114, 115, 117, 118, 119, 120, 121, 123, 127, 129, 130, 132, 133, 135, 140, 141, 142]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=145) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 112, 114, 115, 117, 118, 119, 120, 121, 123, 127, 129, 130, 132, 133, 135, 140, 141, 142]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 2165 (start 12) gridRef14x571 := runRef14x571

theorem grid : Lift.gate 146 13 12 frame split 25875
    (Carrier.stop 146 schedule gridRef14x571) = true := by decide +kernel

theorem entered : Lift.Entry rule 25875 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,26,30⟩ 145 12 25875
    (Carrier.stop 146 schedule gridRef14x571) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25875 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25875 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 142 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 112, 114, 115, 117, 118, 119, 120, 121, 123, 127, 129, 130, 132, 133, 135, 140, 141, 142]

theorem transferred : RawEntry witness split 25875 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25875 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25875 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25875) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25875+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25875) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25875 frame ∧
      Highway (fun i => orbit v (25875+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x571
