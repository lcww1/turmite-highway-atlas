import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder036 154 0xa00b00c00d00e00f00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000000000100200000100000000100000000000000100000000000000100000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 5318
#last_grid gridOrder036 runOrder036

namespace Order036
def rule := Lift.literal 153 [9, 20, 31, 42, 53, 67, 68, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 86, 89, 90, 91, 93, 103, 114, 125, 136, 147]
def split : Second.Split 9 := ⟨6,4,3,0,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,1),.north⟩
def schedule := 0xa00b00c00d00e00f00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000000000100200000100000000100000000000000100000000000000100000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[9, 20, 31, 42, 53, 67, 68, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 86, 89, 90, 91, 93, 103, 114, 125, 136, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=153) (rs:=[9, 20, 31, 42, 53, 67, 68, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 86, 89, 90, 91, 93, 103, 114, 125, 136, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 5318 (start 22) gridOrder036 := runOrder036

theorem grid : Lift.gate 154 30 22 frame split 42867
    (Carrier.stop 154 schedule gridOrder036) = true := by decide +kernel

theorem entered : Lift.Entry rule 42867 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,40,36⟩ 153 22 42867
    (Carrier.stop 154 schedule gridOrder036) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42867 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42867 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 67, 68, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 86, 89, 90, 91, 93]

theorem transferred : RawEntry witness split 42867 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42867 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42867 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42867) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42867+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42867) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42867 frame ∧
      Highway (fun i => orbit v (42867+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order036
