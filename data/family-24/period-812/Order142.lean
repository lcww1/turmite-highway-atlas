import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder142 147 0xa00000100200000100200000000000000000000100000000100000000000100200000000100200300400000100000100000000000100000000100000100000100000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 3092
#last_grid gridOrder142 runOrder142

namespace Order142
def rule := Lift.literal 146 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 109, 110, 112, 113, 114, 116, 118, 123, 124, 127, 128, 129, 131, 132, 134, 135, 136, 137, 138, 139, 142, 145]
def split : Second.Split 9 := ⟨5,1,7,1,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xa00000100200000100200000000000000000000100000000100000000000100200000000100200300400000100000100000000000100000000100000100000100000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 109, 110, 112, 113, 114, 116, 118, 123, 124, 127, 128, 129, 131, 132, 134, 135, 136, 137, 138, 139, 142, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 109, 110, 112, 113, 114, 116, 118, 123, 124, 127, 128, 129, 131, 132, 134, 135, 136, 137, 138, 139, 142, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 3092 (start 14) gridOrder142 := runOrder142

theorem grid : Lift.gate 147 13 14 frame split 26569
    (Carrier.stop 147 schedule gridOrder142) = true := by decide +kernel

theorem entered : Lift.Entry rule 26569 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,30,29⟩ 146 14 26569
    (Carrier.stop 147 schedule gridOrder142) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26569 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26569 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 109, 110, 112, 113, 114, 116, 118, 123, 124, 127, 128, 129, 131, 132, 134, 135, 136, 137, 138, 139, 142, 145]

theorem transferred : RawEntry witness split 26569 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26569 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26569 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26569) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26569+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26569) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26569 frame ∧
      Highway (fun i => orbit v (26569+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order142
