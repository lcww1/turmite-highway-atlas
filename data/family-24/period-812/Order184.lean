import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder184 129 0xa00b00000000100200300000000000000000100000100200300400000000100200000000100200000000000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2732
#last_grid gridOrder184 runOrder184

namespace Order184
def rule := Lift.literal 128 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 115, 117, 118, 119, 120, 121, 125, 126]
def split : Second.Split 9 := ⟨4,5,5,2,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00000000100200300000000000000000100000100200300400000000100200000000100200000000000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 115, 117, 118, 119, 120, 121, 125, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=128) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 115, 117, 118, 119, 120, 121, 125, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 2732 (start 13) gridOrder184 := runOrder184

theorem grid : Lift.gate 129 13 13 frame split 21241
    (Carrier.stop 129 schedule gridOrder184) = true := by decide +kernel

theorem entered : Lift.Entry rule 21241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,26,32⟩ 128 13 21241
    (Carrier.stop 129 schedule gridOrder184) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21241 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21241 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 126 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 115, 117, 118, 119, 120, 121, 125, 126]

theorem transferred : RawEntry witness split 21241 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21241 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21241 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21241) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21241+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21241) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21241 frame ∧
      Highway (fun i => orbit v (21241+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order184
