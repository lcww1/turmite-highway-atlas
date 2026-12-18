import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder182 151 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000000100200300000100000100000100000000100000000100000000000100000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 4713
#last_grid gridOrder182 runOrder182

namespace Order182
def rule := Lift.literal 150 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 70, 71, 72, 74, 75, 77, 78, 80, 82, 84, 88, 89, 90, 103, 114, 125, 136, 147]
def split : Second.Split 9 := ⟨2,2,2,4,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-4),.east⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000000100200300000100000100000100000000100000000100000000000100000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 70, 71, 72, 74, 75, 77, 78, 80, 82, 84, 88, 89, 90, 103, 114, 125, 136, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=150) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 70, 71, 72, 74, 75, 77, 78, 80, 82, 84, 88, 89, 90, 103, 114, 125, 136, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 4713 (start 23) gridOrder182 := runOrder182

theorem grid : Lift.gate 151 30 23 frame split 39092
    (Carrier.stop 151 schedule gridOrder182) = true := by decide +kernel

theorem entered : Lift.Entry rule 39092 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,43,37⟩ 150 23 39092
    (Carrier.stop 151 schedule gridOrder182) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39092 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39092 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 70, 71, 72, 74, 75, 77, 78, 80, 82, 84, 88, 89, 90]

theorem transferred : RawEntry witness split 39092 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39092 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39092 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=39092) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39092+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=39092) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39092 frame ∧
      Highway (fun i => orbit v (39092+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order182
