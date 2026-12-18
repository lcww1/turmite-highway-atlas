import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder083 167 0xa00b00c00000100200300000100000000000100000000100000000100000100000000100200300000000000000000000000100200300400500000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 5195
#last_grid gridOrder083 runOrder083

namespace Order083
def rule := Lift.literal 166 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 134, 135, 136, 137, 138, 139, 140, 144, 145, 147, 149, 150, 152, 153, 155, 156, 157, 159, 163]
def split : Second.Split 9 := ⟨1,0,3,5,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00000100200300000100000000000100000000100000000100000100000000100200300000000000000000000000100200300400500000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 134, 135, 136, 137, 138, 139, 140, 144, 145, 147, 149, 150, 152, 153, 155, 156, 157, 159, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=166) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 134, 135, 136, 137, 138, 139, 140, 144, 145, 147, 149, 150, 152, 153, 155, 156, 157, 159, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 5195 (start 21) gridOrder083 := runOrder083

theorem grid : Lift.gate 167 27 21 frame split 42805
    (Carrier.stop 167 schedule gridOrder083) = true := by decide +kernel

theorem entered : Lift.Entry rule 42805 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,40,38⟩ 166 21 42805
    (Carrier.stop 167 schedule gridOrder083) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42805 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42805 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 134, 135, 136, 137, 138, 139, 140, 144, 145, 147, 149, 150, 152, 153, 155, 156, 157, 159, 163]

theorem transferred : RawEntry witness split 42805 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42805 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42805 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42805) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42805+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42805) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42805 frame ∧
      Highway (fun i => orbit v (42805+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order083
