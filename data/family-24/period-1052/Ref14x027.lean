import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x027 167 0xd00000000100000100000000100000000100000100000100200000100200300000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 3159
#last_grid gridRef14x027 runRef14x027

namespace Ref14x027
def rule := Lift.literal 166 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 154, 156, 157, 159, 160, 162, 164, 165]
def split : Second.Split 12 := ⟨0,2,1,9,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xd00000000100000100000000100000000100000100000100200000100200300000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 154, 156, 157, 159, 160, 162, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=166) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 154, 156, 157, 159, 160, 162, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 3159 (start 11) gridRef14x027 := runRef14x027

theorem grid : Lift.gate 167 19 11 frame split 32804
    (Carrier.stop 167 schedule gridRef14x027) = true := by decide +kernel

theorem entered : Lift.Entry rule 32804 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,31,31⟩ 166 11 32804
    (Carrier.stop 167 schedule gridRef14x027) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32804 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32804 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 154, 156, 157, 159, 160, 162, 164, 165]

theorem transferred : RawEntry witness split 32804 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32804 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32804 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32804) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32804+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32804) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32804 frame ∧
      Highway (fun i => orbit v (32804+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x027
