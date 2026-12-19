import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder146 176 0xb00c00d00e00000000000000100000000100000000000100200000100200300400000100200000100000100200000000100200300400000100000100000100000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 13431
#last_grid gridOrder146 runOrder146

namespace Order146
def rule := Lift.literal 175 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 158, 161, 162, 163, 165, 166, 168, 169, 170, 171]
def split : Second.Split 10 := ⟨6,4,7,1,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-14),.east⟩
def schedule := 0xb00c00d00e00000000000000100000000100000000000100200000100200300400000100200000100000100200000000100200300400000100000100000100000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 158, 161, 162, 163, 165, 166, 168, 169, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 158, 161, 162, 163, 165, 166, 168, 169, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 13431 (start 27) gridOrder146 := runOrder146

theorem grid : Lift.gate 176 22 27 frame split 95344
    (Carrier.stop 176 schedule gridOrder146) = true := by decide +kernel

theorem entered : Lift.Entry rule 95344 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-24,57,47⟩ 175 27 95344
    (Carrier.stop 176 schedule gridOrder146) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95344 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95344 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 158, 161, 162, 163, 165, 166, 168, 169, 170, 171]

theorem transferred : RawEntry witness split 95344 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95344 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95344 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=95344) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95344+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=95344) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95344 frame ∧
      Highway (fun i => orbit v (95344+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order146
