import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder097 112 0xa00b00c00d00e00f01001100000100200300400500600700800900000000000000000100000000100000000100000100200300000000000000000100200000000100200300000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 1853
#last_grid gridOrder097 runOrder097

namespace Order097
def rule := Lift.literal 111 [9, 20, 31, 42, 53, 63, 65, 69, 70, 73, 74, 75, 76, 77, 81, 83, 84, 86, 87, 89, 90, 91, 92, 93, 103]
def split : Second.Split 9 := ⟨5,6,2,1,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900000000000000000100000000100000000100000100200300000000000000000100200000000100200300000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 112 schedule :=
  Lift.checked (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 65, 69, 70, 73, 74, 75, 76, 77, 81, 83, 84, 86, 87, 89, 90, 91, 92, 93, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 65, 69, 70, 73, 74, 75, 76, 77, 81, 83, 84, 86, 87, 89, 90, 91, 92, 93, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 112 schedule 1853 (start 14) gridOrder097 := runOrder097

theorem grid : Lift.gate 112 13 14 frame split 17551
    (Carrier.stop 112 schedule gridOrder097) = true := by decide +kernel

theorem entered : Lift.Entry rule 17551 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,23,26⟩ 111 14 17551
    (Carrier.stop 112 schedule gridOrder097) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17551 ≤ 111 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17551 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 65, 69, 70, 73, 74, 75, 76, 77, 81, 83, 84, 86, 87, 89, 90, 91, 92, 93]

theorem transferred : RawEntry witness split 17551 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17551 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17551 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=17551) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17551+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=17551) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 111 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17551 frame ∧
      Highway (fun i => orbit v (17551+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=111) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order097
