import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder172 172 0xb00000100000100200000000000100200300400500000000000100200300400500000100000000100200300400500000100200300000100000000100000100000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 19416
#last_grid gridOrder172 runOrder172

namespace Order172
def rule := Lift.literal 171 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 131, 133, 134, 136, 140, 146, 147, 149, 155, 156, 157, 163, 164, 165, 168, 170]
def split : Second.Split 10 := ⟨6,2,3,1,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0xb00000100000100200000000000100200300400500000000000100200300400500000100000000100200300400500000100200300000100000000100000100000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 131, 133, 134, 136, 140, 146, 147, 149, 155, 156, 157, 163, 164, 165, 168, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=171) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 131, 133, 134, 136, 140, 146, 147, 149, 155, 156, 157, 163, 164, 165, 168, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 19416 (start 23) gridOrder172 := runOrder172

theorem grid : Lift.gate 172 16 23 frame split 101330
    (Carrier.stop 172 schedule gridOrder172) = true := by decide +kernel

theorem entered : Lift.Entry rule 101330 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,53,43⟩ 171 23 101330
    (Carrier.stop 172 schedule gridOrder172) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101330 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101330 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 131, 133, 134, 136, 140, 146, 147, 149, 155, 156, 157, 163, 164, 165, 168, 170]

theorem transferred : RawEntry witness split 101330 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101330 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101330 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=101330) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101330+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=101330) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101330 frame ∧
      Highway (fun i => orbit v (101330+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order172
