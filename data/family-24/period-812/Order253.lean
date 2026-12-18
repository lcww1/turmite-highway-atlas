import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder253 152 0xa00b00000100200000000100000100200000000100200300000000000100000000100200300400500000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 4889
#last_grid gridOrder253 runOrder253

namespace Order253
def rule := Lift.literal 151 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 130, 131, 133, 134, 135, 139, 140, 143, 145, 146, 149]
def split : Second.Split 9 := ⟨3,1,3,3,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00000100200000000100000100200000000100200300000000000100000000100200300400500000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 130, 131, 133, 134, 135, 139, 140, 143, 145, 146, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=151) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 130, 131, 133, 134, 135, 139, 140, 143, 145, 146, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4889 (start 22) gridOrder253 := runOrder253

theorem grid : Lift.gate 152 28 22 frame split 42397
    (Carrier.stop 152 schedule gridOrder253) = true := by decide +kernel

theorem entered : Lift.Entry rule 42397 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,41,36⟩ 151 22 42397
    (Carrier.stop 152 schedule gridOrder253) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42397 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42397 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 130, 131, 133, 134, 135, 139, 140, 143, 145, 146, 149]

theorem transferred : RawEntry witness split 42397 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42397 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42397 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42397) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42397+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42397) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42397 frame ∧
      Highway (fun i => orbit v (42397+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order253
