import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder027 118 0xa00b00000000100200000000000100000100200300000100200300400500600700800900000000000100000000100000000000100000100000000000000000000100200300400000000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 2972
#last_grid gridOrder027 runOrder027

namespace Order027
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 91, 92, 93, 103, 107, 109, 110, 111, 114, 115]
def split : Second.Split 9 := ⟨0,2,7,6,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-10),.south⟩
def schedule := 0xa00b00000000100200000000000100000100200300000100200300400500600700800900000000000100000000100000000000100000100000000000000000000100200300400000000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 91, 92, 93, 103, 107, 109, 110, 111, 114, 115]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 91, 92, 93, 103, 107, 109, 110, 111, 114, 115]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 2972 (start 16) gridOrder027 := runOrder027

theorem grid : Lift.gate 118 19 16 frame split 24165
    (Carrier.stop 118 schedule gridOrder027) = true := by decide +kernel

theorem entered : Lift.Entry rule 24165 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-17,33,28⟩ 117 16 24165
    (Carrier.stop 118 schedule gridOrder027) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24165 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24165 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 91, 92, 93, 103, 107, 109, 110, 111, 114, 115]

theorem transferred : RawEntry witness split 24165 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24165 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24165 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24165) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24165+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24165) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24165 frame ∧
      Highway (fun i => orbit v (24165+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order027
