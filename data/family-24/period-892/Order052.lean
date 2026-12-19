import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder052 120 0xb00c00d00e00f01001101201300000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 2613
#last_grid gridOrder052 runOrder052

namespace Order052
def rule := Lift.literal 119 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110]
def split : Second.Split 10 := ⟨0,4,8,7,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xb00c00d00e00f01001101201300000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 2613 (start 16) gridOrder052 := runOrder052

theorem grid : Lift.gate 120 15 16 frame split 26984
    (Carrier.stop 120 schedule gridOrder052) = true := by decide +kernel

theorem entered : Lift.Entry rule 26984 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,32,29⟩ 119 16 26984
    (Carrier.stop 120 schedule gridOrder052) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26984 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26984 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99]

theorem transferred : RawEntry witness split 26984 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26984 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26984 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26984) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26984+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26984) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26984 frame ∧
      Highway (fun i => orbit v (26984+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order052
