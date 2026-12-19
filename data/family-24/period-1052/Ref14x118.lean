import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x118 166 0xd00e00f00000000100000000000100200300400500000100200000100000000000100200300000100000100200000000000000000100000100000100000100200300000000000000000000000100000000100200300000100200300000000100200300000000000000000000100200000000100200000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 13 "" 16384 4522
#last_grid gridRef14x118 runRef14x118

namespace Ref14x118
def rule := Lift.literal 165 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 144, 145, 146, 148, 151, 157, 158, 159, 161, 162]
def split : Second.Split 12 := ⟨0,9,1,9,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00f00000000100000000000100200300400500000100200000100000000000100200300000100000100200000000000000000100000100000100000100200300000000000000000000000100000000100200300000100200300000000100200300000000000000000000100200000000100200000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 144, 145, 146, 148, 151, 157, 158, 159, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 144, 145, 146, 148, 151, 157, 158, 159, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 4522 (start 13) gridRef14x118 := runRef14x118

theorem grid : Lift.gate 166 20 13 frame split 39202
    (Carrier.stop 166 schedule gridRef14x118) = true := by decide +kernel

theorem entered : Lift.Entry rule 39202 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,31,32⟩ 165 13 39202
    (Carrier.stop 166 schedule gridRef14x118) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39202 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39202 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 133, 134, 135, 138, 140, 144, 145, 146, 148, 151, 157, 158, 159, 161, 162]

theorem transferred : RawEntry witness split 39202 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39202 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39202 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39202) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39202+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39202) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39202 frame ∧
      Highway (fun i => orbit v (39202+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x118
