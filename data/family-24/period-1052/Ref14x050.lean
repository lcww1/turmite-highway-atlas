import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x050 181 0xd00000100000000000100000000100000000100000000100000100200000000000100200300000100200000000100000100200300000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 4480
#last_grid gridRef14x050 runRef14x050

namespace Ref14x050
def rule := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 151, 152, 155, 159, 160, 161, 164, 166, 167, 169, 170, 172, 173, 175, 176, 177, 179]
def split : Second.Split 12 := ⟨0,3,11,9,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-7),.east⟩
def schedule := 0xd00000100000000000100000000100000000100000000100000100200000000000100200300000100200000000100000100200300000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 151, 152, 155, 159, 160, 161, 164, 166, 167, 169, 170, 172, 173, 175, 176, 177, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 151, 152, 155, 159, 160, 161, 164, 166, 167, 169, 170, 172, 173, 175, 176, 177, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 4480 (start 12) gridRef14x050 := runRef14x050

theorem grid : Lift.gate 181 20 12 frame split 37130
    (Carrier.stop 181 schedule gridRef14x050) = true := by decide +kernel

theorem entered : Lift.Entry rule 37130 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,33,32⟩ 180 12 37130
    (Carrier.stop 181 schedule gridRef14x050) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37130 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37130 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 151, 152, 155, 159, 160, 161, 164, 166, 167, 169, 170, 172, 173, 175, 176, 177, 179]

theorem transferred : RawEntry witness split 37130 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37130 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37130 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37130) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37130+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37130) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37130 frame ∧
      Highway (fun i => orbit v (37130+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x050
