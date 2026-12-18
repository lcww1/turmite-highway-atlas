import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder157 138 0xa00b00c00000100000100000100000000000000100000100200000000100000000100200000100000000000000000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 3867
#last_grid gridOrder157 runOrder157

namespace Order157
def rule := Lift.literal 137 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 113, 116, 117, 119, 120, 123, 125, 126, 127, 128, 130, 132, 134]
def split : Second.Split 9 := ⟨5,0,2,1,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xa00b00c00000100000100000100000000000000100000100200000000100000000100200000100000000000000000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 113, 116, 117, 119, 120, 123, 125, 126, 127, 128, 130, 132, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 113, 116, 117, 119, 120, 123, 125, 126, 127, 128, 130, 132, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 3867 (start 17) gridOrder157 := runOrder157

theorem grid : Lift.gate 138 13 17 frame split 33183
    (Carrier.stop 138 schedule gridOrder157) = true := by decide +kernel

theorem entered : Lift.Entry rule 33183 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-14,35,29⟩ 137 17 33183
    (Carrier.stop 138 schedule gridOrder157) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33183 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33183 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 113, 116, 117, 119, 120, 123, 125, 126, 127, 128, 130, 132, 134]

theorem transferred : RawEntry witness split 33183 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33183 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33183 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33183) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33183+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33183) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33183 frame ∧
      Highway (fun i => orbit v (33183+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order157
