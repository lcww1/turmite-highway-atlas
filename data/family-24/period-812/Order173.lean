import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder173 165 0xa00b00c00d00000000000000100000100000100000100000000000100000000000000000100200300400500000100000000100000000100000000100200000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 8178
#last_grid gridOrder173 runOrder173

namespace Order173
def rule := Lift.literal 164 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 123, 126, 127, 129, 130, 132, 133, 135, 141, 142, 143, 144, 145, 147, 148, 149, 151, 153, 155, 157, 158, 159, 160]
def split : Second.Split 9 := ⟨2,1,3,4,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00000000000000100000100000100000100000000000100000000000000000100200300400500000100000000100000000100000000100200000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 123, 126, 127, 129, 130, 132, 133, 135, 141, 142, 143, 144, 145, 147, 148, 149, 151, 153, 155, 157, 158, 159, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=164) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 123, 126, 127, 129, 130, 132, 133, 135, 141, 142, 143, 144, 145, 147, 148, 149, 151, 153, 155, 157, 158, 159, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 8178 (start 21) gridOrder173 := runOrder173

theorem grid : Lift.gate 165 23 21 frame split 55907
    (Carrier.stop 165 schedule gridOrder173) = true := by decide +kernel

theorem entered : Lift.Entry rule 55907 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,41,42⟩ 164 21 55907
    (Carrier.stop 165 schedule gridOrder173) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55907 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55907 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 123, 126, 127, 129, 130, 132, 133, 135, 141, 142, 143, 144, 145, 147, 148, 149, 151, 153, 155, 157, 158, 159, 160]

theorem transferred : RawEntry witness split 55907 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55907 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55907 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55907) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55907+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55907) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55907 frame ∧
      Highway (fun i => orbit v (55907+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order173
