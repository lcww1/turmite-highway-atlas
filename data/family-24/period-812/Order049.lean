import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder049 116 0xa00b00000100000000000100000000100000100000000100200000000100200300400000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 2893
#last_grid gridOrder049 runOrder049

namespace Order049
def rule := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 97, 98, 101, 102, 104, 106, 107, 109, 110, 111, 113]
def split : Second.Split 9 := ⟨6,3,0,0,4,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00b00000100000000000100000000100000100000000100200000000100200300400000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 116 schedule :=
  Lift.checked (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 97, 98, 101, 102, 104, 106, 107, 109, 110, 111, 113]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 97, 98, 101, 102, 104, 106, 107, 109, 110, 111, 113]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 116 schedule 2893 (start 15) gridOrder049 := runOrder049

theorem grid : Lift.gate 116 13 15 frame split 25591
    (Carrier.stop 116 schedule gridOrder049) = true := by decide +kernel

theorem entered : Lift.Entry rule 25591 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-16,26,35⟩ 115 15 25591
    (Carrier.stop 116 schedule gridOrder049) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25591 ≤ 115 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25591 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 97, 98, 101, 102, 104, 106, 107, 109, 110, 111, 113]

theorem transferred : RawEntry witness split 25591 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25591 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25591 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25591) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25591+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25591) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 115 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25591 frame ∧
      Highway (fun i => orbit v (25591+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=115) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order049
