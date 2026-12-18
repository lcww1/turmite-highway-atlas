import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder093 157 0xa00b00c00000100200300400500600000100200300400000100000000100200300400000000000000000000000100200000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 6059
#last_grid gridOrder093 runOrder093

namespace Order093
def rule := Lift.literal 156 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 127, 128, 129, 130, 131, 132, 133, 138, 139, 141, 146, 153]
def split : Second.Split 9 := ⟨1,1,3,5,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00000100200300400500600000100200300400000100000000100200300400000000000000000000000100200000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 127, 128, 129, 130, 131, 132, 133, 138, 139, 141, 146, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=156) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 127, 128, 129, 130, 131, 132, 133, 138, 139, 141, 146, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 6059 (start 21) gridOrder093 := runOrder093

theorem grid : Lift.gate 157 27 21 frame split 48957
    (Carrier.stop 157 schedule gridOrder093) = true := by decide +kernel

theorem entered : Lift.Entry rule 48957 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,40,38⟩ 156 21 48957
    (Carrier.stop 157 schedule gridOrder093) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48957 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48957 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 127, 128, 129, 130, 131, 132, 133, 138, 139, 141, 146, 153]

theorem transferred : RawEntry witness split 48957 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48957 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48957 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=48957) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48957+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=48957) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48957 frame ∧
      Highway (fun i => orbit v (48957+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order093
