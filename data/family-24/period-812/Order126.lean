import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder126 167 0xa00b00c00000100200300000100000100200000000100200000000000100000000000100000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000000000100000000100200000100200300400000000000000100000100200300000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 9094
#last_grid gridOrder126 runOrder126

namespace Order126
def rule := Lift.literal 166 [9, 20, 31, 42, 53, 63, 65, 68, 69, 73, 75, 76, 77, 78, 83, 86, 87, 89, 90, 91, 92, 103, 114, 125, 136, 138, 139, 141, 142, 144, 145, 146, 148, 149, 150, 153, 154, 157, 159, 163]
def split : Second.Split 9 := ⟨5,3,3,1,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,24),.west⟩
def schedule := 0xa00b00c00000100200300000100000100200000000100200000000000100000000000100000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000000000100000000100200000100200300400000000000000100000100200300000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 73, 75, 76, 77, 78, 83, 86, 87, 89, 90, 91, 92, 103, 114, 125, 136, 138, 139, 141, 142, 144, 145, 146, 148, 149, 150, 153, 154, 157, 159, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=166) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 73, 75, 76, 77, 78, 83, 86, 87, 89, 90, 91, 92, 103, 114, 125, 136, 138, 139, 141, 142, 144, 145, 146, 148, 149, 150, 153, 154, 157, 159, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 9094 (start 23) gridOrder126 := runOrder126

theorem grid : Lift.gate 167 16 23 frame split 68412
    (Carrier.stop 167 schedule gridOrder126) = true := by decide +kernel

theorem entered : Lift.Entry rule 68412 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-19,46,48⟩ 166 23 68412
    (Carrier.stop 167 schedule gridOrder126) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68412 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68412 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [9, 20, 31, 42, 53, 63, 65, 68, 69, 73, 75, 76, 77, 78, 83, 86, 87, 89, 90, 91, 92, 103, 114, 125, 136, 138, 139, 141, 142, 144, 145, 146, 148, 149, 150, 153, 154, 157, 159, 163]

theorem transferred : RawEntry witness split 68412 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68412 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68412 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=68412) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68412+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=68412) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68412 frame ∧
      Highway (fun i => orbit v (68412+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order126
