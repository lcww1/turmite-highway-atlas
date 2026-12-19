import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x066 166 0xd00000000000000100200300000100200000000000100200300400000100200300000100000100200300000100000100200000000100000100000100000100200300000000000000000000000100000000100200300000100200300000000100200300000000000000000000100200000000100200000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 4072
#last_grid gridRef14x066 runRef14x066

namespace Ref14x066
def rule := Lift.literal 165 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 135, 137, 141, 143, 147, 152, 153, 154, 157, 161, 162, 163, 164]
def split : Second.Split 12 := ⟨0,5,1,9,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000000000000100200300000100200000000000100200300400000100200300000100000100200300000100000100200000000100000100000100000100200300000000000000000000000100000000100200300000100200300000000100200300000000000000000000100200000000100200000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 135, 137, 141, 143, 147, 152, 153, 154, 157, 161, 162, 163, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 135, 137, 141, 143, 147, 152, 153, 154, 157, 161, 162, 163, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 4072 (start 15) gridRef14x066 := runRef14x066

theorem grid : Lift.gate 166 20 15 frame split 33502
    (Carrier.stop 166 schedule gridRef14x066) = true := by decide +kernel

theorem entered : Lift.Entry rule 33502 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,32,29⟩ 165 15 33502
    (Carrier.stop 166 schedule gridRef14x066) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33502 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33502 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [12, 26, 40, 54, 68, 81, 82, 84, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 103, 104, 108, 112, 113, 115, 116, 117, 118, 119, 120, 121, 125, 127, 129, 131, 132, 135, 137, 141, 143, 147, 152, 153, 154, 157, 161, 162, 163, 164]

theorem transferred : RawEntry witness split 33502 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33502 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33502 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33502) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33502+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33502) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33502 frame ∧
      Highway (fun i => orbit v (33502+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x066
