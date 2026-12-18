import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder171 154 0xa00000100200000000000100200000000000000100200000100200000100000000000000100000100200300400000000100200300000100000100000000000100200000100200300400500000100200300400500600700800900a00000100000000000100200300400500600000000000100200000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2994
#last_grid gridOrder171 runOrder171

namespace Order171
def rule := Lift.literal 153 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 103, 109, 112, 113, 114, 116, 118, 122, 123, 128, 130, 131, 132, 133, 135, 138, 141, 142, 143, 144, 147, 148, 149, 152]
def split : Second.Split 9 := ⟨2,1,1,4,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xa00000100200000000000100200000000000000100200000100200000100000000000000100000100200300400000000100200300000100000100000000000100200000100200300400500000100200300400500600700800900a00000100000000000100200300400500600000000000100200000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 103, 109, 112, 113, 114, 116, 118, 122, 123, 128, 130, 131, 132, 133, 135, 138, 141, 142, 143, 144, 147, 148, 149, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=153) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 103, 109, 112, 113, 114, 116, 118, 122, 123, 128, 130, 131, 132, 133, 135, 138, 141, 142, 143, 144, 147, 148, 149, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 2994 (start 14) gridOrder171 := runOrder171

theorem grid : Lift.gate 154 14 14 frame split 27529
    (Carrier.stop 154 schedule gridOrder171) = true := by decide +kernel

theorem entered : Lift.Entry rule 27529 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-22,28,34⟩ 153 14 27529
    (Carrier.stop 154 schedule gridOrder171) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27529 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27529 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 103, 109, 112, 113, 114, 116, 118, 122, 123, 128, 130, 131, 132, 133, 135, 138, 141, 142, 143, 144, 147, 148, 149, 152]

theorem transferred : RawEntry witness split 27529 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27529 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27529 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27529) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27529+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27529) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27529 frame ∧
      Highway (fun i => orbit v (27529+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order171
