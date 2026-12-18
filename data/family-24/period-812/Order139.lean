import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder139 124 0xa00b00c00000100000100200000000100000000000100000000100200000100200300400000000000000100200000100000000000100200300000100000100000000100000000000100000000100200000100200300400500600000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 3355
#last_grid gridOrder139 runOrder139

namespace Order139
def rule := Lift.literal 123 [9, 20, 31, 42, 53, 63, 70, 73, 74, 76, 77, 78, 80, 81, 83, 85, 89, 90, 91, 93, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 114, 115, 118, 120]
def split : Second.Split 9 := ⟨1,5,9,5,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00000100000100200000000100000000000100000000100200000100200300400000000000000100200000100000000000100200300000100000100000000100000000000100000000100200000100200300400500600000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 70, 73, 74, 76, 77, 78, 80, 81, 83, 85, 89, 90, 91, 93, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 114, 115, 118, 120]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 70, 73, 74, 76, 77, 78, 80, 81, 83, 85, 89, 90, 91, 93, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 114, 115, 118, 120]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 3355 (start 17) gridOrder139 := runOrder139

theorem grid : Lift.gate 124 14 17 frame split 27879
    (Carrier.stop 124 schedule gridOrder139) = true := by decide +kernel

theorem entered : Lift.Entry rule 27879 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,31,36⟩ 123 17 27879
    (Carrier.stop 124 schedule gridOrder139) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27879 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27879 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 120 [9, 20, 31, 42, 53, 63, 70, 73, 74, 76, 77, 78, 80, 81, 83, 85, 89, 90, 91, 93, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 114, 115, 118, 120]

theorem transferred : RawEntry witness split 27879 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27879 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27879 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27879) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27879+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27879) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27879 frame ∧
      Highway (fun i => orbit v (27879+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order139
