import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder034 156 0xb00000000000100000000100200300400500000100200300400000000000100000000100000000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2712
#last_grid gridOrder034 runOrder034

namespace Order034
def rule := Lift.literal 155 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 128, 129, 130, 131, 133, 134, 136, 137, 138, 143, 149, 150, 152, 153, 154]
def split : Second.Split 10 := ⟨0,3,1,7,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xb00000000000100000000100200300400500000100200300400000000000100000000100000000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 128, 129, 130, 131, 133, 134, 136, 137, 138, 143, 149, 150, 152, 153, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=155) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 128, 129, 130, 131, 133, 134, 136, 137, 138, 143, 149, 150, 152, 153, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 2712 (start 12) gridOrder034 := runOrder034

theorem grid : Lift.gate 156 20 12 frame split 25750
    (Carrier.stop 156 schedule gridOrder034) = true := by decide +kernel

theorem entered : Lift.Entry rule 25750 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,30,31⟩ 155 12 25750
    (Carrier.stop 156 schedule gridOrder034) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25750 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25750 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 128, 129, 130, 131, 133, 134, 136, 137, 138, 143, 149, 150, 152, 153, 154]

theorem transferred : RawEntry witness split 25750 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25750 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25750 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25750) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25750+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25750) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25750 frame ∧
      Highway (fun i => orbit v (25750+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order034
