import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder263 109 0xb00000000100200000100200000000100200300400000000100200000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 1345
#last_grid gridOrder263 runOrder263

namespace Order263
def rule := Lift.literal 108 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 99, 100, 103, 106, 107]
def split : Second.Split 10 := ⟨2,5,10,5,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000000100200000100200000000100200300400000000100200000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 109 schedule :=
  Lift.checked (k:=108) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 99, 100, 103, 106, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=108) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 99, 100, 103, 106, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 109 schedule 1345 (start 12) gridOrder263 := runOrder263

theorem grid : Lift.gate 109 13 12 frame split 15227
    (Carrier.stop 109 schedule gridOrder263) = true := by decide +kernel

theorem entered : Lift.Entry rule 15227 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,24,27⟩ 108 12 15227
    (Carrier.stop 109 schedule gridOrder263) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15227 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15227 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 107 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 99, 100, 103, 106, 107]

theorem transferred : RawEntry witness split 15227 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15227 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15227 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15227) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15227+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15227) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15227 frame ∧
      Highway (fun i => orbit v (15227+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order263
