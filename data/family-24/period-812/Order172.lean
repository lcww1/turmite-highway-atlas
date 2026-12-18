import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder172 159 0xa00b00000100000100000000000000100000000000000000100200000100200000100200000100200300400000100000000100000000000100000100200300400000000100200000000000100000000000100000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 4832
#last_grid gridOrder172 runOrder172

namespace Order172
def rule := Lift.literal 158 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 106, 107, 109, 110, 111, 114, 115, 120, 122, 123, 124, 126, 127, 129, 134, 137, 140, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 156]
def split : Second.Split 9 := ⟨4,6,7,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xa00b00000100000100000000000000100000000000000000100200000100200000100200000100200300400000100000000100000000000100000100200300400000000100200000000000100000000000100000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 106, 107, 109, 110, 111, 114, 115, 120, 122, 123, 124, 126, 127, 129, 134, 137, 140, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=158) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 106, 107, 109, 110, 111, 114, 115, 120, 122, 123, 124, 126, 127, 129, 134, 137, 140, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 4832 (start 18) gridOrder172 := runOrder172

theorem grid : Lift.gate 159 19 18 frame split 27485
    (Carrier.stop 159 schedule gridOrder172) = true := by decide +kernel

theorem entered : Lift.Entry rule 27485 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-19,28,31⟩ 158 18 27485
    (Carrier.stop 159 schedule gridOrder172) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27485 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27485 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 106, 107, 109, 110, 111, 114, 115, 120, 122, 123, 124, 126, 127, 129, 134, 137, 140, 143, 144, 145, 146, 147, 149, 150, 151, 152, 154, 156]

theorem transferred : RawEntry witness split 27485 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27485 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27485 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27485) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27485+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27485) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27485 frame ∧
      Highway (fun i => orbit v (27485+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order172
