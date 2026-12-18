import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder088 137 0xa00b00c00000000000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000100000100200300400000100000000000100000000000000000000000000000100000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 27 "" 16384 7053
#last_grid gridOrder088 runOrder088

namespace Order088
def rule := Lift.literal 136 [9, 20, 31, 42, 53, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 88, 90, 92, 103, 114, 125, 130, 131, 132, 133]
def split : Second.Split 9 := ⟨1,0,8,5,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,23),.west⟩
def schedule := 0xa00b00c00000000000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000100000100200300400000100000000000100000000000000000000000000000100000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 88, 90, 92, 103, 114, 125, 130, 131, 132, 133]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=136) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 88, 90, 92, 103, 114, 125, 130, 131, 132, 133]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 7053 (start 27) gridOrder088 := runOrder088

theorem grid : Lift.gate 137 16 27 frame split 50490
    (Carrier.stop 137 schedule gridOrder088) = true := by decide +kernel

theorem entered : Lift.Entry rule 50490 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-13,39,41⟩ 136 27 50490
    (Carrier.stop 137 schedule gridOrder088) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50490 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50490 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 133 [9, 20, 31, 42, 53, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 88, 90, 92, 103, 114, 125, 130, 131, 132, 133]

theorem transferred : RawEntry witness split 50490 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50490 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50490 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50490) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50490+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50490) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50490 frame ∧
      Highway (fun i => orbit v (50490+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order088
