import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder046 140 0xb00c00d00e00f00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000000000100000100200000100000100200300000000000100200300400000100200300400500000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 1431
#last_grid gridOrder046 runOrder046

namespace Order046
def rule := Lift.literal 139 [10, 22, 34, 46, 58, 69, 70, 76, 81, 82, 83, 87, 89, 92, 94, 95, 96, 110, 122, 134]
def split : Second.Split 10 := ⟨0,4,2,7,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00c00d00e00f00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000000000100000100200000100000100200300000000000100200300400000100200300400500000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 140 schedule :=
  Lift.checked (k:=139) (rs:=[10, 22, 34, 46, 58, 69, 70, 76, 81, 82, 83, 87, 89, 92, 94, 95, 96, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=139) (rs:=[10, 22, 34, 46, 58, 69, 70, 76, 81, 82, 83, 87, 89, 92, 94, 95, 96, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 140 schedule 1431 (start 14) gridOrder046 := runOrder046

theorem grid : Lift.gate 140 13 14 frame split 15575
    (Carrier.stop 140 schedule gridOrder046) = true := by decide +kernel

theorem entered : Lift.Entry rule 15575 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,22,26⟩ 139 14 15575
    (Carrier.stop 140 schedule gridOrder046) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15575 ≤ 139 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15575 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 76, 81, 82, 83, 87, 89, 92, 94, 95, 96]

theorem transferred : RawEntry witness split 15575 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15575 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15575 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15575) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15575+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15575) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 139 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15575 frame ∧
      Highway (fun i => orbit v (15575+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=139) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order046
