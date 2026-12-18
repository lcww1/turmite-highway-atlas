import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder005 138 0xa00b00000000100000100000100200000000000100000100000100000000000000000100200300000000100200000100200000100000000100000000000100200300000100000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 3382
#last_grid gridOrder005 runOrder005

namespace Order005
def rule := Lift.literal 137 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 111, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127, 130, 132, 134, 135]
def split : Second.Split 9 := ⟨0,0,5,6,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xa00b00000000100000100000100200000000000100000100000100000000000000000100200300000000100200000100200000100000000100000000000100200300000100000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 111, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127, 130, 132, 134, 135]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 111, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127, 130, 132, 134, 135]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 3382 (start 12) gridOrder005 := runOrder005

theorem grid : Lift.gate 138 13 12 frame split 25637
    (Carrier.stop 138 schedule gridOrder005) = true := by decide +kernel

theorem entered : Lift.Entry rule 25637 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-17,23,36⟩ 137 12 25637
    (Carrier.stop 138 schedule gridOrder005) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25637 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25637 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 135 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 111, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127, 130, 132, 134, 135]

theorem transferred : RawEntry witness split 25637 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25637 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25637 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25637) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25637+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25637) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25637 frame ∧
      Highway (fun i => orbit v (25637+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order005
