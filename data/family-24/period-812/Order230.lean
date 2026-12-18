import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder230 113 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100000000000100000100000100200300400000100000100000100000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 1688
#last_grid gridOrder230 runOrder230

namespace Order230
def rule := Lift.literal 112 [9, 20, 31, 42, 53, 66, 67, 69, 70, 71, 73, 75, 77, 79, 84, 86, 88, 89, 90, 92, 103]
def split : Second.Split 9 := ⟨2,7,0,4,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-2),.west⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100000000000100000100000100200300400000100000100000100000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 113 schedule :=
  Lift.checked (k:=112) (rs:=[9, 20, 31, 42, 53, 66, 67, 69, 70, 71, 73, 75, 77, 79, 84, 86, 88, 89, 90, 92, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=112) (rs:=[9, 20, 31, 42, 53, 66, 67, 69, 70, 71, 73, 75, 77, 79, 84, 86, 88, 89, 90, 92, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 113 schedule 1688 (start 19) gridOrder230 := runOrder230

theorem grid : Lift.gate 113 30 19 frame split 18732
    (Carrier.stop 113 schedule gridOrder230) = true := by decide +kernel

theorem entered : Lift.Entry rule 18732 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,25,36⟩ 112 19 18732
    (Carrier.stop 113 schedule gridOrder230) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18732 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18732 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 66, 67, 69, 70, 71, 73, 75, 77, 79, 84, 86, 88, 89, 90, 92]

theorem transferred : RawEntry witness split 18732 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18732 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18732 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18732) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18732+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18732) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18732 frame ∧
      Highway (fun i => orbit v (18732+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order230
