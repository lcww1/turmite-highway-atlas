import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder105 116 0xa00000000100200300000000000000100200300000000100200300000100200300000000000100200000100200300000100200300400000000100000000100200300400500600000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2515
#last_grid gridOrder105 runOrder105

namespace Order105
def rule := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 113, 114]
def split : Second.Split 9 := ⟨5,5,4,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000000100200300000000000000100200300000000100200300000100200300000000000100200000100200300000100200300400000000100000000100200300400500600000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 116 schedule :=
  Lift.checked (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 113, 114]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 113, 114]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 116 schedule 2515 (start 14) gridOrder105 := runOrder105

theorem grid : Lift.gate 116 14 14 frame split 19939
    (Carrier.stop 116 schedule gridOrder105) = true := by decide +kernel

theorem entered : Lift.Entry rule 19939 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-17,28,27⟩ 115 14 19939
    (Carrier.stop 116 schedule gridOrder105) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19939 ≤ 115 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19939 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 114 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 113, 114]

theorem transferred : RawEntry witness split 19939 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19939 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19939 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19939) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19939+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19939) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 115 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19939 frame ∧
      Highway (fun i => orbit v (19939+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=115) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order105
