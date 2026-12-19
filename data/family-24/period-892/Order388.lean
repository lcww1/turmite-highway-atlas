import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder388 194 0xb00c00000100000000100000000100200000000100200000000100200300400000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 34 "" 16384 7393
#last_grid gridOrder388 runOrder388

namespace Order388
def rule := Lift.literal 193 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 172, 177, 178, 181, 182, 185, 186, 188, 189, 191]
def split : Second.Split 10 := ⟨3,8,3,4,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-15),.south⟩
def schedule := 0xb00c00000100000000100000000100200000000100200000000100200300400000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 172, 177, 178, 181, 182, 185, 186, 188, 189, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=193) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 172, 177, 178, 181, 182, 185, 186, 188, 189, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 7393 (start 34) gridOrder388 := runOrder388

theorem grid : Lift.gate 194 14 34 frame split 68291
    (Carrier.stop 194 schedule gridOrder388) = true := by decide +kernel

theorem entered : Lift.Entry rule 68291 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-17,50,43⟩ 193 34 68291
    (Carrier.stop 194 schedule gridOrder388) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68291 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68291 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 172, 177, 178, 181, 182, 185, 186, 188, 189, 191]

theorem transferred : RawEntry witness split 68291 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68291 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68291 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=68291) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68291+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=68291) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68291 frame ∧
      Highway (fun i => orbit v (68291+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order388
