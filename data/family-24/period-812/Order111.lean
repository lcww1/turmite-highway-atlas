import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder111 137 0xa00b00000000000000100200300400000100200000000000100200300000000000000100200000100000000100000000100000100200300400500600700800900000100000100200000100200300400000100000100000000100000100000100200300400000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 4474
#last_grid gridOrder111 runOrder111

namespace Order111
def rule := Lift.literal 136 [9, 20, 31, 42, 53, 63, 64, 66, 69, 74, 76, 78, 79, 81, 83, 88, 91, 93, 103, 105, 106, 108, 109, 111, 114, 115, 116, 117, 121, 122, 123, 126, 131, 132, 133, 134]
def split : Second.Split 9 := ⟨5,4,8,1,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-18),.south⟩
def schedule := 0xa00b00000000000000100200300400000100200000000000100200300000000000000100200000100000000100000000100000100200300400500600700800900000100000100200000100200300400000100000100000000100000100000100200300400000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 74, 76, 78, 79, 81, 83, 88, 91, 93, 103, 105, 106, 108, 109, 111, 114, 115, 116, 117, 121, 122, 123, 126, 131, 132, 133, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 74, 76, 78, 79, 81, 83, 88, 91, 93, 103, 105, 106, 108, 109, 111, 114, 115, 116, 117, 121, 122, 123, 126, 131, 132, 133, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 4474 (start 16) gridOrder111 := runOrder111

theorem grid : Lift.gate 137 13 16 frame split 37125
    (Carrier.stop 137 schedule gridOrder111) = true := by decide +kernel

theorem entered : Lift.Entry rule 37125 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,40,36⟩ 136 16 37125
    (Carrier.stop 137 schedule gridOrder111) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37125 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37125 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 66, 69, 74, 76, 78, 79, 81, 83, 88, 91, 93, 103, 105, 106, 108, 109, 111, 114, 115, 116, 117, 121, 122, 123, 126, 131, 132, 133, 134]

theorem transferred : RawEntry witness split 37125 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37125 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37125 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37125) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37125+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37125) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37125 frame ∧
      Highway (fun i => orbit v (37125+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order111
