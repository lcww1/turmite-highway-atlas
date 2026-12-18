import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder137 143 0xa00b00000000100000100200300000000000000000100200300400500600000000000000000000000000000100200300400000100000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 4017
#last_grid gridOrder137 runOrder137

namespace Order137
def rule := Lift.literal 142 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 114, 115, 116, 117, 118, 119, 120, 121, 122, 129, 130, 131, 132, 133, 137, 139, 140]
def split : Second.Split 9 := ⟨5,2,2,1,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xa00b00000000100000100200300000000000000000100200300400500600000000000000000000000000000100200300400000100000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 114, 115, 116, 117, 118, 119, 120, 121, 122, 129, 130, 131, 132, 133, 137, 139, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=142) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 114, 115, 116, 117, 118, 119, 120, 121, 122, 129, 130, 131, 132, 133, 137, 139, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 4017 (start 15) gridOrder137 := runOrder137

theorem grid : Lift.gate 143 13 15 frame split 32795
    (Carrier.stop 143 schedule gridOrder137) = true := by decide +kernel

theorem entered : Lift.Entry rule 32795 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-14,31,29⟩ 142 15 32795
    (Carrier.stop 143 schedule gridOrder137) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32795 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32795 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 114, 115, 116, 117, 118, 119, 120, 121, 122, 129, 130, 131, 132, 133, 137, 139, 140]

theorem transferred : RawEntry witness split 32795 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32795 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32795 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32795) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32795+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32795) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32795 frame ∧
      Highway (fun i => orbit v (32795+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order137
