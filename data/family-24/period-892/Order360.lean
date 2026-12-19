import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder360 181 0xb00000000100000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200000000000100200000100200300400500000000000100000000100000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 6101
#last_grid gridOrder360 runOrder360

namespace Order360
def rule := Lift.literal 180 [10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158, 171, 174, 176, 178, 179]
def split : Second.Split 10 := ⟨4,3,2,3,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,24),.north⟩
def schedule := 0xb00000000100000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200000000000100200000100200300400500000000000100000000100000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158, 171, 174, 176, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=180) (rs:=[10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158, 171, 174, 176, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 6101 (start 24) gridOrder360 := runOrder360

theorem grid : Lift.gate 181 14 24 frame split 53857
    (Carrier.stop 181 schedule gridOrder360) = true := by decide +kernel

theorem entered : Lift.Entry rule 53857 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-11,43,38⟩ 180 24 53857
    (Carrier.stop 181 schedule gridOrder360) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53857 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53857 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99]

theorem transferred : RawEntry witness split 53857 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53857 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53857 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53857) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53857+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53857) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53857 frame ∧
      Highway (fun i => orbit v (53857+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order360
