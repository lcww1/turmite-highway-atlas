import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder024 132 0xa00000100000100200300400000100000000100000100200000000100200300000000100200000000100200000000000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 3187
#last_grid gridOrder024 runOrder024

namespace Order024
def rule := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 114, 115, 118, 120, 121, 123, 128, 130]
def split : Second.Split 9 := ⟨0,2,4,6,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000100000100200300400000100000000100000100200000000100200300000000100200000000100200000000000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 114, 115, 118, 120, 121, 123, 128, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 114, 115, 118, 120, 121, 123, 128, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 3187 (start 12) gridOrder024 := runOrder024

theorem grid : Lift.gate 132 13 12 frame split 25735
    (Carrier.stop 132 schedule gridOrder024) = true := by decide +kernel

theorem entered : Lift.Entry rule 25735 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-16,26,36⟩ 131 12 25735
    (Carrier.stop 132 schedule gridOrder024) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25735 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25735 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 106, 109, 110, 114, 115, 118, 120, 121, 123, 128, 130]

theorem transferred : RawEntry witness split 25735 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25735 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25735 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25735) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25735+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25735) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25735 frame ∧
      Highway (fun i => orbit v (25735+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order024
