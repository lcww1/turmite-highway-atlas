import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder017 134 0xa00000000100000100200000000100000100000000100200000000100200300400500000000100000100000100200300400500600700800900a00b00c00d00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 4176
#last_grid gridOrder017 runOrder017

namespace Order017
def rule := Lift.literal 133 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 105, 107, 109, 110, 116, 117, 120, 121, 123, 125, 126, 129, 131, 132]
def split : Second.Split 9 := ⟨0,1,7,6,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xa00000000100000100200000000100000100000000100200000000100200300400500000000100000100000100200300400500600700800900a00b00c00d00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 105, 107, 109, 110, 116, 117, 120, 121, 123, 125, 126, 129, 131, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 105, 107, 109, 110, 116, 117, 120, 121, 123, 125, 126, 129, 131, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 4176 (start 18) gridOrder017 := runOrder017

theorem grid : Lift.gate 134 18 18 frame split 27197
    (Carrier.stop 134 schedule gridOrder017) = true := by decide +kernel

theorem entered : Lift.Entry rule 27197 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,29,31⟩ 133 18 27197
    (Carrier.stop 134 schedule gridOrder017) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27197 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27197 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 105, 107, 109, 110, 116, 117, 120, 121, 123, 125, 126, 129, 131, 132]

theorem transferred : RawEntry witness split 27197 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27197 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27197 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27197) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27197+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27197) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27197 frame ∧
      Highway (fun i => orbit v (27197+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order017
