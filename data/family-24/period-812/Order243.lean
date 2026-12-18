import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder243 167 0xa00b00000100000100200300400000000100200000100200300000000000100200300000000000000000100200000000100000000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 10634
#last_grid gridOrder243 runOrder243

namespace Order243
def rule := Lift.literal 166 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 131, 132, 133, 135, 136, 139, 140, 141, 142, 143, 147, 148, 149, 153, 156, 157, 162, 164]
def split : Second.Split 9 := ⟨3,0,3,3,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00000100000100200300400000000100200000100200300000000000100200300000000000000000100200000000100000000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 131, 132, 133, 135, 136, 139, 140, 141, 142, 143, 147, 148, 149, 153, 156, 157, 162, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=166) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 131, 132, 133, 135, 136, 139, 140, 141, 142, 143, 147, 148, 149, 153, 156, 157, 162, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 10634 (start 21) gridOrder243 := runOrder243

theorem grid : Lift.gate 167 26 21 frame split 73063
    (Carrier.stop 167 schedule gridOrder243) = true := by decide +kernel

theorem entered : Lift.Entry rule 73063 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-26,43,50⟩ 166 21 73063
    (Carrier.stop 167 schedule gridOrder243) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73063 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73063 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 131, 132, 133, 135, 136, 139, 140, 141, 142, 143, 147, 148, 149, 153, 156, 157, 162, 164]

theorem transferred : RawEntry witness split 73063 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73063 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73063 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=73063) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73063+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=73063) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73063 frame ∧
      Highway (fun i => orbit v (73063+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order243
