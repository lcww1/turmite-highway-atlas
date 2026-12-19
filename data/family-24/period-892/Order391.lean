import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder391 127 0xb00000100000100000000000000100000100200000100000100200300400500000000000000100000100000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 2845
#last_grid gridOrder391 runOrder391

namespace Order391
def rule := Lift.literal 126 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 100, 102, 103, 104, 105, 111, 113, 116, 118, 119, 120, 121, 123, 125]
def split : Second.Split 10 := ⟨4,0,4,3,8,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100000100000000000000100000100200000100000100200300400500000000000000100000100000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 100, 102, 103, 104, 105, 111, 113, 116, 118, 119, 120, 121, 123, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 100, 102, 103, 104, 105, 111, 113, 116, 118, 119, 120, 121, 123, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 2845 (start 21) gridOrder391 := runOrder391

theorem grid : Lift.gate 127 13 21 frame split 23303
    (Carrier.stop 127 schedule gridOrder391) = true := by decide +kernel

theorem entered : Lift.Entry rule 23303 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,31,30⟩ 126 21 23303
    (Carrier.stop 127 schedule gridOrder391) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23303 ≤ 126 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23303 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 125 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 100, 102, 103, 104, 105, 111, 113, 116, 118, 119, 120, 121, 123, 125]

theorem transferred : RawEntry witness split 23303 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23303 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23303 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23303) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23303+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23303) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 126 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23303 frame ∧
      Highway (fun i => orbit v (23303+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=126) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order391
