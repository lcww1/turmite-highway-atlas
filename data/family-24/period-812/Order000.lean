import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder000 117 0xa00000000000100200300000000000000000000000000100200300400500600700800900000000000000000000000000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2149
#last_grid gridOrder000 runOrder000

namespace Order000
def rule := Lift.literal 116 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 102, 103, 104, 105, 106, 107, 108, 109, 113, 114, 115]
def split : Second.Split 9 := ⟨6,7,9,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000000000100200300000000000000000000000000100200300400500600700800900000000000000000000000000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 117 schedule :=
  Lift.checked (k:=116) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 102, 103, 104, 105, 106, 107, 108, 109, 113, 114, 115]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=116) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 102, 103, 104, 105, 106, 107, 108, 109, 113, 114, 115]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 117 schedule 2149 (start 12) gridOrder000 := runOrder000

theorem grid : Lift.gate 117 13 12 frame split 16447
    (Carrier.stop 117 schedule gridOrder000) = true := by decide +kernel

theorem entered : Lift.Entry rule 16447 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,26,27⟩ 116 12 16447
    (Carrier.stop 117 schedule gridOrder000) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16447 ≤ 116 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16447 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 102, 103, 104, 105, 106, 107, 108, 109, 113, 114, 115]

theorem transferred : RawEntry witness split 16447 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16447 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16447 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16447) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16447+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16447) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 116 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16447 frame ∧
      Highway (fun i => orbit v (16447+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=116) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order000
