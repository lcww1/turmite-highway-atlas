import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x206 167 0xd00000000100000100000000000000100200000000100000000000000000000100000100000100000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 3084
#last_grid gridRef14x206 runRef14x206

namespace Ref14x206
def rule := Lift.literal 166 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 142, 144, 146, 147, 148, 149, 150, 151, 153, 154, 157, 158, 159, 160, 162, 164, 165]
def split : Second.Split 12 := ⟨8,6,1,1,4,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000000100000100000000000000100200000000100000000000000000000100000100000100000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 142, 144, 146, 147, 148, 149, 150, 151, 153, 154, 157, 158, 159, 160, 162, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=166) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 142, 144, 146, 147, 148, 149, 150, 151, 153, 154, 157, 158, 159, 160, 162, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 3084 (start 19) gridRef14x206 := runRef14x206

theorem grid : Lift.gate 167 22 19 frame split 34714
    (Carrier.stop 167 schedule gridRef14x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 34714 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,36,31⟩ 166 19 34714
    (Carrier.stop 167 schedule gridRef14x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34714 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34714 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 142, 144, 146, 147, 148, 149, 150, 151, 153, 154, 157, 158, 159, 160, 162, 164, 165]

theorem transferred : RawEntry witness split 34714 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34714 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34714 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34714) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34714+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34714) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34714 frame ∧
      Highway (fun i => orbit v (34714+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x206
