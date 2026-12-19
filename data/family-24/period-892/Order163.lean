import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder163 157 0xb00c00000100000100200300000100200000100200300000000100200000100200300000100000100200000100200300000100000000000100200300400500600700800900000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 3924
#last_grid gridOrder163 runOrder163

namespace Order163
def rule := Lift.literal 156 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 122, 124, 128, 131, 133, 137, 140, 141, 145, 148, 152, 154]
def split : Second.Split 10 := ⟨6,3,1,1,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00c00000100000100200300000100200000100200300000000100200000100200300000100000100200000100200300000100000000000100200300400500600700800900000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 122, 124, 128, 131, 133, 137, 140, 141, 145, 148, 152, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 122, 124, 128, 131, 133, 137, 140, 141, 145, 148, 152, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 3924 (start 11) gridOrder163 := runOrder163

theorem grid : Lift.gate 157 20 11 frame split 32906
    (Carrier.stop 157 schedule gridOrder163) = true := by decide +kernel

theorem entered : Lift.Entry rule 32906 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,30,33⟩ 156 11 32906
    (Carrier.stop 157 schedule gridOrder163) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32906 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32906 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 120, 121, 122, 124, 128, 131, 133, 137, 140, 141, 145, 148, 152, 154]

theorem transferred : RawEntry witness split 32906 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32906 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32906 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32906) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32906+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32906) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32906 frame ∧
      Highway (fun i => orbit v (32906+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order163
