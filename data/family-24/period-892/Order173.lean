import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder173 160 0xb00c00000000000100200000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400000000100200300000000000100200000000100000100000000100000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 4628
#last_grid gridOrder173 runOrder173

namespace Order173
def rule := Lift.literal 159 [10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 151, 152, 155, 156, 157]
def split : Second.Split 10 := ⟨1,6,8,6,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xb00c00000000000100200000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400000000100200300000000000100200000000100000100000000100000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 151, 152, 155, 156, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=159) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 151, 152, 155, 156, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 4628 (start 18) gridOrder173 := runOrder173

theorem grid : Lift.gate 160 19 18 frame split 40397
    (Carrier.stop 160 schedule gridOrder173) = true := by decide +kernel

theorem entered : Lift.Entry rule 40397 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-19,33,41⟩ 159 18 40397
    (Carrier.stop 160 schedule gridOrder173) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40397 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40397 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 151, 152, 155, 156, 157]

theorem transferred : RawEntry witness split 40397 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40397 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40397 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40397) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40397+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40397) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40397 frame ∧
      Highway (fun i => orbit v (40397+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order173
