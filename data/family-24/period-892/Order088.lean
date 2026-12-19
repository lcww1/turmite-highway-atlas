import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder088 118 0xb00000000000000100200000000000000100200300400500600700800000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 2097
#last_grid gridOrder088 runOrder088

namespace Order088
def rule := Lift.literal 117 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 110, 113, 114, 115, 116]
def split : Second.Split 10 := ⟨7,0,10,0,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00000000000000100200000000000000100200300400500600700800000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 110, 113, 114, 115, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=117) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 110, 113, 114, 115, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 2097 (start 14) gridOrder088 := runOrder088

theorem grid : Lift.gate 118 14 14 frame split 20827
    (Carrier.stop 118 schedule gridOrder088) = true := by decide +kernel

theorem entered : Lift.Entry rule 20827 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,26,28⟩ 117 14 20827
    (Carrier.stop 118 schedule gridOrder088) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20827 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20827 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 110, 113, 114, 115, 116]

theorem transferred : RawEntry witness split 20827 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20827 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20827 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20827) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20827+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20827) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20827 frame ∧
      Highway (fun i => orbit v (20827+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order088
