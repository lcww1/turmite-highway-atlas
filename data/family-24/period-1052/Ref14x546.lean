import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x546 165 0xd00e00000000000100200300000100200000000000100000000100200300400000100000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 2554
#last_grid gridRef14x546 runRef14x546

namespace Ref14x546
def rule := Lift.literal 164 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 148, 149, 151, 152, 153, 156, 160, 161, 162]
def split : Second.Split 12 := ⟨3,9,0,6,1,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00000000000100200300000100200000000000100000000100200300400000100000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 148, 149, 151, 152, 153, 156, 160, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 148, 149, 151, 152, 153, 156, 160, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 2554 (start 15) gridRef14x546 := runRef14x546

theorem grid : Lift.gate 165 20 15 frame split 29398
    (Carrier.stop 165 schedule gridRef14x546) = true := by decide +kernel

theorem entered : Lift.Entry rule 29398 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,32,29⟩ 164 15 29398
    (Carrier.stop 165 schedule gridRef14x546) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29398 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29398 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 148, 149, 151, 152, 153, 156, 160, 161, 162]

theorem transferred : RawEntry witness split 29398 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29398 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29398 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=29398) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29398+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=29398) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29398 frame ∧
      Highway (fun i => orbit v (29398+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x546
