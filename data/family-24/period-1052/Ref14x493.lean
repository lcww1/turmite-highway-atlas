import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x493 159 0xd00e00f01000000100200000000100200300400000000000000000100000100200000000100200300000100200300000000100000100000100200000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2227
#last_grid gridRef14x493 runRef14x493

namespace Ref14x493
def rule := Lift.literal 158 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 124, 126, 127, 131, 135, 136, 139, 141, 142, 143, 144, 145, 150, 151, 154]
def split : Second.Split 12 := ⟨3,4,12,6,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01000000100200000000100200300400000000000000000100000100200000000100200300000100200300000000100000100000100200000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 124, 126, 127, 131, 135, 136, 139, 141, 142, 143, 144, 145, 150, 151, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 124, 126, 127, 131, 135, 136, 139, 141, 142, 143, 144, 145, 150, 151, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 2227 (start 11) gridRef14x493 := runRef14x493

theorem grid : Lift.gate 159 13 11 frame split 24975
    (Carrier.stop 159 schedule gridRef14x493) = true := by decide +kernel

theorem entered : Lift.Entry rule 24975 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,26,29⟩ 158 11 24975
    (Carrier.stop 159 schedule gridRef14x493) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24975 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24975 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 124, 126, 127, 131, 135, 136, 139, 141, 142, 143, 144, 145, 150, 151, 154]

theorem transferred : RawEntry witness split 24975 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24975 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24975 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=24975) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24975+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=24975) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24975 frame ∧
      Highway (fun i => orbit v (24975+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x493
