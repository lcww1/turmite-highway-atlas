import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder237 147 0xa00b00000000000100200300000100000000000100200300400000000100200300400000000000100200000000100000000100200000000000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 4197
#last_grid gridOrder237 runOrder237

namespace Order237
def rule := Lift.literal 146 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 115, 117, 118, 121, 122, 123, 128, 129, 134, 135, 136, 138, 142, 143, 144]
def split : Second.Split 9 := ⟨4,0,2,2,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xa00b00000000000100200300000100000000000100200300400000000100200300400000000000100200000000100000000100200000000000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 115, 117, 118, 121, 122, 123, 128, 129, 134, 135, 136, 138, 142, 143, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 115, 117, 118, 121, 122, 123, 128, 129, 134, 135, 136, 138, 142, 143, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 4197 (start 17) gridOrder237 := runOrder237

theorem grid : Lift.gate 147 18 17 frame split 25447
    (Carrier.stop 147 schedule gridOrder237) = true := by decide +kernel

theorem entered : Lift.Entry rule 25447 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-17,33,26⟩ 146 17 25447
    (Carrier.stop 147 schedule gridOrder237) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25447 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25447 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 115, 117, 118, 121, 122, 123, 128, 129, 134, 135, 136, 138, 142, 143, 144]

theorem transferred : RawEntry witness split 25447 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25447 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25447 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25447) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25447+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25447) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25447 frame ∧
      Highway (fun i => orbit v (25447+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order237
