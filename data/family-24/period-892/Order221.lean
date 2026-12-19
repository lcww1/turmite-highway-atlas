import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder221 121 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2093
#last_grid gridOrder221 runOrder221

namespace Order221
def rule := Lift.literal 120 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 110]
def split : Second.Split 10 := ⟨2,2,1,5,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 121 schedule :=
  Lift.checked (k:=120) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=120) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 121 schedule 2093 (start 12) gridOrder221 := runOrder221

theorem grid : Lift.gate 121 19 12 frame split 21780
    (Carrier.stop 121 schedule gridOrder221) = true := by decide +kernel

theorem entered : Lift.Entry rule 21780 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,32,26⟩ 120 12 21780
    (Carrier.stop 121 schedule gridOrder221) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21780 ≤ 120 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21780 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99]

theorem transferred : RawEntry witness split 21780 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21780 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21780 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21780) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21780+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21780) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 120 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21780 frame ∧
      Highway (fun i => orbit v (21780+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=120) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order221
