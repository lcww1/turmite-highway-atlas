import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder103 146 0xa00000000100200000100000000000000100200000000000000100000100200300000000100200300400500600700000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 5270
#last_grid gridOrder103 runOrder103

namespace Order103
def rule := Lift.literal 145 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 123, 127, 129, 130, 131, 132, 135, 136, 137, 138, 140, 143, 144]
def split : Second.Split 9 := ⟨5,5,6,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00000000100200000100000000000000100200000000000000100000100200300000000100200300400500600700000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 123, 127, 129, 130, 131, 132, 135, 136, 137, 138, 140, 143, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=145) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 123, 127, 129, 130, 131, 132, 135, 136, 137, 138, 140, 143, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 5270 (start 21) gridOrder103 := runOrder103

theorem grid : Lift.gate 146 26 21 frame split 43775
    (Carrier.stop 146 schedule gridOrder103) = true := by decide +kernel

theorem entered : Lift.Entry rule 43775 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,41,37⟩ 145 21 43775
    (Carrier.stop 146 schedule gridOrder103) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43775 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43775 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 123, 127, 129, 130, 131, 132, 135, 136, 137, 138, 140, 143, 144]

theorem transferred : RawEntry witness split 43775 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43775 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43775 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=43775) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43775+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=43775) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43775 frame ∧
      Highway (fun i => orbit v (43775+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order103
