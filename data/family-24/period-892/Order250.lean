import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder250 191 0xb00000000000000000100200300000000100000100200300400500600000000000000000100200000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 7564
#last_grid gridOrder250 runOrder250

namespace Order250
def rule := Lift.literal 190 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 167, 168, 169, 170, 171, 178, 180, 181, 185, 186, 187, 188, 189]
def split : Second.Split 10 := ⟨5,4,2,2,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,9),.north⟩
def schedule := 0xb00000000000000000100200300000000100000100200300400500600000000000000000100200000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 167, 168, 169, 170, 171, 178, 180, 181, 185, 186, 187, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=190) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 167, 168, 169, 170, 171, 178, 180, 181, 185, 186, 187, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 7564 (start 16) gridOrder250 := runOrder250

theorem grid : Lift.gate 191 16 16 frame split 53815
    (Carrier.stop 191 schedule gridOrder250) = true := by decide +kernel

theorem entered : Lift.Entry rule 53815 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-23,34,37⟩ 190 16 53815
    (Carrier.stop 191 schedule gridOrder250) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53815 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53815 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 164, 167, 168, 169, 170, 171, 178, 180, 181, 185, 186, 187, 188, 189]

theorem transferred : RawEntry witness split 53815 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53815 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53815 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53815) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53815+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53815) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53815 frame ∧
      Highway (fun i => orbit v (53815+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order250
