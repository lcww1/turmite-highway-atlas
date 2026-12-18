import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder166 166 0xa00000100200000000000100200000100000000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 7386
#last_grid gridOrder166 runOrder166

namespace Order166
def rule := Lift.literal 165 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 156, 159, 160, 161, 164]
def split : Second.Split 9 := ⟨4,7,3,2,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00000100200000000000100200000100000000100000000000100000100200000100000100200300400500600000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 156, 159, 160, 161, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=165) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 156, 159, 160, 161, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 7386 (start 21) gridOrder166 := runOrder166

theorem grid : Lift.gate 166 22 21 frame split 53891
    (Carrier.stop 166 schedule gridOrder166) = true := by decide +kernel

theorem entered : Lift.Entry rule 53891 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,44,38⟩ 165 21 53891
    (Carrier.stop 166 schedule gridOrder166) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53891 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53891 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 142, 144, 147, 149, 150, 151, 153, 154, 156, 159, 160, 161, 164]

theorem transferred : RawEntry witness split 53891 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53891 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53891 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=53891) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53891+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=53891) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53891 frame ∧
      Highway (fun i => orbit v (53891+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order166
