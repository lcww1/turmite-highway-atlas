import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x065 159 0xd00e00000000000100200300000000000000000100200300000000100000100200300400000000000100200000000100000100200300000100200300400000100200000100000000100200300400000000000000000100000100200000000000100200000100000100200000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 7506
#last_grid gridRef14x065 runRef14x065

namespace Ref14x065
def rule := Lift.literal 158 [12, 26, 40, 54, 68, 81, 83, 84, 85, 87, 90, 92, 95, 96, 97, 100, 102, 103, 104, 105, 106, 111, 112, 114, 117, 122, 126, 128, 129, 132, 133, 134, 139, 141, 142, 146, 147, 148, 149, 150, 154, 155, 156]
def split : Second.Split 12 := ⟨0,5,0,9,5,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,-15),.east⟩
def schedule := 0xd00e00000000000100200300000000000000000100200300000000100000100200300400000000000100200000000100000100200300000100200300400000100200000100000000100200300400000000000000000100000100200000000000100200000100000100200000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 83, 84, 85, 87, 90, 92, 95, 96, 97, 100, 102, 103, 104, 105, 106, 111, 112, 114, 117, 122, 126, 128, 129, 132, 133, 134, 139, 141, 142, 146, 147, 148, 149, 150, 154, 155, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 83, 84, 85, 87, 90, 92, 95, 96, 97, 100, 102, 103, 104, 105, 106, 111, 112, 114, 117, 122, 126, 128, 129, 132, 133, 134, 139, 141, 142, 146, 147, 148, 149, 150, 154, 155, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 7506 (start 16) gridRef14x065 := runRef14x065

theorem grid : Lift.gate 159 15 16 frame split 72038
    (Carrier.stop 159 schedule gridRef14x065) = true := by decide +kernel

theorem entered : Lift.Entry rule 72038 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,36,54⟩ 158 16 72038
    (Carrier.stop 159 schedule gridRef14x065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72038 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72038 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [12, 26, 40, 54, 68, 81, 83, 84, 85, 87, 90, 92, 95, 96, 97, 100, 102, 103, 104, 105, 106, 111, 112, 114, 117, 122, 126, 128, 129, 132, 133, 134, 139, 141, 142, 146, 147, 148, 149, 150, 154, 155, 156]

theorem transferred : RawEntry witness split 72038 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72038 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72038 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=72038) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72038+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=72038) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72038 frame ∧
      Highway (fun i => orbit v (72038+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x065
