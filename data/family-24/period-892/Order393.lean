import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder393 165 0xb00c00d00e00f01000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300000000000100000000000100000100000000100000100200300400000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 6777
#last_grid gridOrder393 runOrder393

namespace Order393
def rule := Lift.literal 164 [10, 22, 34, 46, 58, 73, 75, 80, 82, 83, 85, 87, 88, 89, 91, 92, 93, 97, 110, 122, 134, 146, 158]
def split : Second.Split 10 := ⟨3,8,8,4,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(27,8),.north⟩
def schedule := 0xb00c00d00e00f01000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300000000000100000000000100000100000000100000100200300400000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[10, 22, 34, 46, 58, 73, 75, 80, 82, 83, 85, 87, 88, 89, 91, 92, 93, 97, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=164) (rs:=[10, 22, 34, 46, 58, 73, 75, 80, 82, 83, 85, 87, 88, 89, 91, 92, 93, 97, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 6777 (start 21) gridOrder393 := runOrder393

theorem grid : Lift.gate 165 28 21 frame split 73193
    (Carrier.stop 165 schedule gridOrder393) = true := by decide +kernel

theorem entered : Lift.Entry rule 73193 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,49,45⟩ 164 21 73193
    (Carrier.stop 165 schedule gridOrder393) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73193 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73193 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 73, 75, 80, 82, 83, 85, 87, 88, 89, 91, 92, 93, 97]

theorem transferred : RawEntry witness split 73193 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73193 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73193 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=73193) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73193+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=73193) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73193 frame ∧
      Highway (fun i => orbit v (73193+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order393
