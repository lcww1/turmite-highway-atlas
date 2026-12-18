import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder161 113 0xa00000000000000100200300400500000100200300400000100200300400500000000000000000100200000000100200000100000100200000100200300400500600000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1946
#last_grid gridOrder161 runOrder161

namespace Order161
def rule := Lift.literal 112 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 83, 84, 87, 88, 89, 90, 91, 97, 102, 108, 109, 110, 111]
def split : Second.Split 9 := ⟨2,0,1,4,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xa00000000000000100200300400500000100200300400000100200300400500000000000000000100200000000100200000100000100200000100200300400500600000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 113 schedule :=
  Lift.checked (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 83, 84, 87, 88, 89, 90, 91, 97, 102, 108, 109, 110, 111]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 83, 84, 87, 88, 89, 90, 91, 97, 102, 108, 109, 110, 111]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 113 schedule 1946 (start 11) gridOrder161 := runOrder161

theorem grid : Lift.gate 113 13 11 frame split 17669
    (Carrier.stop 113 schedule gridOrder161) = true := by decide +kernel

theorem entered : Lift.Entry rule 17669 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,25,29⟩ 112 11 17669
    (Carrier.stop 113 schedule gridOrder161) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17669 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17669 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 83, 84, 87, 88, 89, 90, 91, 97, 102, 108, 109, 110, 111]

theorem transferred : RawEntry witness split 17669 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17669 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17669 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=17669) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17669+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=17669) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17669 frame ∧
      Highway (fun i => orbit v (17669+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order161
