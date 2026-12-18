import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder045 131 0xa00b00000100000100000000100000000000100200300400500600700800900000000100000100200000000100000100200300400500600700800900000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 2706
#last_grid gridOrder045 runOrder045

namespace Order045
def rule := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 102, 103, 106, 108, 109, 119, 120, 121, 123, 124, 126, 128]
def split : Second.Split 9 := ⟨0,4,5,6,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xa00b00000100000100000000100000000000100200300400500600700800900000000100000100200000000100000100200300400500600700800900000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 131 schedule :=
  Lift.checked (k:=130) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 102, 103, 106, 108, 109, 119, 120, 121, 123, 124, 126, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=130) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 102, 103, 106, 108, 109, 119, 120, 121, 123, 124, 126, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 131 schedule 2706 (start 19) gridOrder045 := runOrder045

theorem grid : Lift.gate 131 13 19 frame split 21609
    (Carrier.stop 131 schedule gridOrder045) = true := by decide +kernel

theorem entered : Lift.Entry rule 21609 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,29,30⟩ 130 19 21609
    (Carrier.stop 131 schedule gridOrder045) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21609 ≤ 130 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21609 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 102, 103, 106, 108, 109, 119, 120, 121, 123, 124, 126, 128]

theorem transferred : RawEntry witness split 21609 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21609 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21609 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21609) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21609+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21609) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 130 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21609 frame ∧
      Highway (fun i => orbit v (21609+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=130) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order045
