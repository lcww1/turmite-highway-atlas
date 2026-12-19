import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder032 141 0xb00000100000000000100200000000100200300000100200300000000100200000000000000000000000100000000100000000000100200000100200300000000000100000100200300400000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 13 "" 16384 2835
#last_grid gridOrder032 runOrder032

namespace Order032
def rule := Lift.literal 140 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 103, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 122, 123, 127, 131, 132, 135, 136, 137, 139]
def split : Second.Split 10 := ⟨0,2,10,7,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00000100000000000100200000000100200300000100200300000000100200000000000000000000000100000000100000000000100200000100200300000000000100000100200300400000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 103, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 122, 123, 127, 131, 132, 135, 136, 137, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=140) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 103, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 122, 123, 127, 131, 132, 135, 136, 137, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 2835 (start 13) gridOrder032 := runOrder032

theorem grid : Lift.gate 141 13 13 frame split 23671
    (Carrier.stop 141 schedule gridOrder032) = true := by decide +kernel

theorem entered : Lift.Entry rule 23671 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-20,27,32⟩ 140 13 23671
    (Carrier.stop 141 schedule gridOrder032) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23671 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23671 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 95, 97, 98, 99, 103, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 122, 123, 127, 131, 132, 135, 136, 137, 139]

theorem transferred : RawEntry witness split 23671 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23671 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23671 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23671) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23671+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23671) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23671 frame ∧
      Highway (fun i => orbit v (23671+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order032
