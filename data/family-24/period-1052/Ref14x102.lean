import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x102 181 0xd00000000100000100200000000100200300000100000000000100000100200000100000000100200300000100200000100200300000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 4266
#last_grid gridRef14x102 runRef14x102

namespace Ref14x102
def rule := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 156, 157, 159, 162, 164, 165, 166, 168, 172, 173, 176, 178, 179]
def split : Second.Split 12 := ⟨0,7,11,9,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-7),.east⟩
def schedule := 0xd00000000100000100200000000100200300000100000000000100000100200000100000000100200300000100200000100200300000100200000000100000000000000100000000000000100200000100000100000100200300400500600700000000000000100000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 156, 157, 159, 162, 164, 165, 166, 168, 172, 173, 176, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 156, 157, 159, 162, 164, 165, 166, 168, 172, 173, 176, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 4266 (start 12) gridRef14x102 := runRef14x102

theorem grid : Lift.gate 181 25 12 frame split 39418
    (Carrier.stop 181 schedule gridRef14x102) = true := by decide +kernel

theorem entered : Lift.Entry rule 39418 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,33,39⟩ 180 12 39418
    (Carrier.stop 181 schedule gridRef14x102) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39418 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39418 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 113, 114, 115, 116, 124, 126, 128, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142, 145, 149, 152, 156, 157, 159, 162, 164, 165, 166, 168, 172, 173, 176, 178, 179]

theorem transferred : RawEntry witness split 39418 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39418 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39418 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39418) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39418+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39418) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39418 frame ∧
      Highway (fun i => orbit v (39418+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x102
