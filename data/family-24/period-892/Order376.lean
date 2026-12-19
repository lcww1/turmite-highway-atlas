import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder376 142 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100000100000100200300400000000100200300000000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 5339
#last_grid gridOrder376 runOrder376

namespace Order376
def rule := Lift.literal 141 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 134]
def split : Second.Split 10 := ⟨3,7,2,4,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100000100000100200300400000000100200300000000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 5339 (start 18) gridOrder376 := runOrder376

theorem grid : Lift.gate 142 22 18 frame split 41151
    (Carrier.stop 142 schedule gridOrder376) = true := by decide +kernel

theorem entered : Lift.Entry rule 41151 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,33,38⟩ 141 18 41151
    (Carrier.stop 142 schedule gridOrder376) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41151 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41151 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98]

theorem transferred : RawEntry witness split 41151 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41151 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41151 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41151) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41151+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41151) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41151 frame ∧
      Highway (fun i => orbit v (41151+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order376
