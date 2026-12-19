import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder195 184 0xb00c00d00000000100200000100000100000100200300400500600000100000100000100000000100000000000000000100000100000000100200000100000100200000100200300000000100200300000100200000100200000100000100000100000100200300000100000000000100000000100200300400500600700800000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 3966
#last_grid gridOrder195 runOrder195

namespace Order195
def rule := Lift.literal 183 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 118, 120, 122, 124, 127, 130, 134, 135, 139, 142, 144, 147, 148, 150, 152, 153, 154, 155, 156, 158, 159, 161, 163, 165, 172, 174, 176, 179, 180]
def split : Second.Split 10 := ⟨1,8,8,6,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xb00c00d00000000100200000100000100000100200300400500600000100000100000100000000100000000000000000100000100000000100200000100000100200000100200300000000100200300000100200000100200000100000100000100000100200300000100000000000100000000100200300400500600700800000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 118, 120, 122, 124, 127, 130, 134, 135, 139, 142, 144, 147, 148, 150, 152, 153, 154, 155, 156, 158, 159, 161, 163, 165, 172, 174, 176, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=183) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 118, 120, 122, 124, 127, 130, 134, 135, 139, 142, 144, 147, 148, 150, 152, 153, 154, 155, 156, 158, 159, 161, 163, 165, 172, 174, 176, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 3966 (start 18) gridOrder195 := runOrder195

theorem grid : Lift.gate 184 14 18 frame split 28653
    (Carrier.stop 184 schedule gridOrder195) = true := by decide +kernel

theorem entered : Lift.Entry rule 28653 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-14,29,28⟩ 183 18 28653
    (Carrier.stop 184 schedule gridOrder195) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28653 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28653 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 118, 120, 122, 124, 127, 130, 134, 135, 139, 142, 144, 147, 148, 150, 152, 153, 154, 155, 156, 158, 159, 161, 163, 165, 172, 174, 176, 179, 180]

theorem transferred : RawEntry witness split 28653 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28653 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28653 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28653) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28653+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28653) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28653 frame ∧
      Highway (fun i => orbit v (28653+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order195
