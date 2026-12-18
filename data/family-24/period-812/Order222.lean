import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder222 150 0xa00000000000100000000000100000000000100000000000000000000100000100200300400000000100000000100200300000000100000100200300000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 3189
#last_grid gridOrder222 runOrder222

namespace Order222
def rule := Lift.literal 149 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 113, 115, 116, 120, 121, 123, 124, 129, 131, 132, 133, 134, 135, 136, 138, 139, 140, 142, 143, 144, 146, 147, 148]
def split : Second.Split 9 := ⟨2,6,2,4,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xa00000000000100000000000100000000000100000000000000000000100000100200300400000000100000000100200300000000100000100200300000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 113, 115, 116, 120, 121, 123, 124, 129, 131, 132, 133, 134, 135, 136, 138, 139, 140, 142, 143, 144, 146, 147, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=149) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 113, 115, 116, 120, 121, 123, 124, 129, 131, 132, 133, 134, 135, 136, 138, 139, 140, 142, 143, 144, 146, 147, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 3189 (start 17) gridOrder222 := runOrder222

theorem grid : Lift.gate 150 18 17 frame split 20175
    (Carrier.stop 150 schedule gridOrder222) = true := by decide +kernel

theorem entered : Lift.Entry rule 20175 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-17,27,26⟩ 149 17 20175
    (Carrier.stop 150 schedule gridOrder222) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20175 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20175 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 113, 115, 116, 120, 121, 123, 124, 129, 131, 132, 133, 134, 135, 136, 138, 139, 140, 142, 143, 144, 146, 147, 148]

theorem transferred : RawEntry witness split 20175 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20175 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20175 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20175) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20175+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20175) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20175 frame ∧
      Highway (fun i => orbit v (20175+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order222
