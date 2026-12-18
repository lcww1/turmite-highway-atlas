import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder098 152 0xa00b00000100000100000100000100200000100000000000100200000100000000000100200300000100000000100000100200300400500600000100200300400500600700800900000100200300400500600700800900000000100200000100000000100000100000100000100000000100000000000000100000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 30 "" 16384 6497
#last_grid gridOrder098 runOrder098

namespace Order098
def rule := Lift.literal 151 [9, 20, 31, 42, 53, 66, 70, 72, 73, 74, 75, 77, 78, 80, 82, 84, 86, 87, 89, 92, 93, 103, 113, 120, 122, 123, 125, 129, 130, 131, 133, 136, 137, 138, 140, 143, 145, 147, 149]
def split : Second.Split 9 := ⟨5,6,1,1,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,18),.north⟩
def schedule := 0xa00b00000100000100000100000100200000100000000000100200000100000000000100200300000100000000100000100200300400500600000100200300400500600700800900000100200300400500600700800900000000100200000100000000100000100000100000100000000100000000000000100000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[9, 20, 31, 42, 53, 66, 70, 72, 73, 74, 75, 77, 78, 80, 82, 84, 86, 87, 89, 92, 93, 103, 113, 120, 122, 123, 125, 129, 130, 131, 133, 136, 137, 138, 140, 143, 145, 147, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=151) (rs:=[9, 20, 31, 42, 53, 66, 70, 72, 73, 74, 75, 77, 78, 80, 82, 84, 86, 87, 89, 92, 93, 103, 113, 120, 122, 123, 125, 129, 130, 131, 133, 136, 137, 138, 140, 143, 145, 147, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 6497 (start 30) gridOrder098 := runOrder098

theorem grid : Lift.gate 152 15 30 frame split 50817
    (Carrier.stop 152 schedule gridOrder098) = true := by decide +kernel

theorem entered : Lift.Entry rule 50817 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-18,43,40⟩ 151 30 50817
    (Carrier.stop 152 schedule gridOrder098) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50817 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50817 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [9, 20, 31, 42, 53, 66, 70, 72, 73, 74, 75, 77, 78, 80, 82, 84, 86, 87, 89, 92, 93, 103, 113, 120, 122, 123, 125, 129, 130, 131, 133, 136, 137, 138, 140, 143, 145, 147, 149]

theorem transferred : RawEntry witness split 50817 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50817 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50817 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50817) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50817+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50817) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50817 frame ∧
      Highway (fun i => orbit v (50817+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order098
