import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x170 142 0xd00e00000000100200000100000100200300000000000100200300400500000100200300000000100000100200000100200300400000100000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 3129
#last_grid gridRef14x170 runRef14x170

namespace Ref14x170
def rule := Lift.literal 141 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 121, 127, 128, 129, 133, 135, 138, 139]
def split : Second.Split 12 := ⟨1,2,1,8,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00e00000000100200000100000100200300000000000100200300400500000100200300000000100000100200000100200300400000100000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 121, 127, 128, 129, 133, 135, 138, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=141) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 121, 127, 128, 129, 133, 135, 138, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 3129 (start 24) gridRef14x170 := runRef14x170

theorem grid : Lift.gate 142 13 24 frame split 33495
    (Carrier.stop 142 schedule gridRef14x170) = true := by decide +kernel

theorem entered : Lift.Entry rule 33495 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-12,36,27⟩ 141 24 33495
    (Carrier.stop 142 schedule gridRef14x170) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33495 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33495 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 106, 111, 114, 116, 117, 121, 127, 128, 129, 133, 135, 138, 139]

theorem transferred : RawEntry witness split 33495 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33495 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33495 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33495) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33495+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33495) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33495 frame ∧
      Highway (fun i => orbit v (33495+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x170
