import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder318 154 0xb00000000000000000100000100200000100000000100200300400000000100200300400000000100000100000000100200300400500600000100200000000000000100000100200300400500600700800900000100000100000000000000000100200000100000100200000000100200300000000000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 6229
#last_grid gridOrder318 runOrder318

namespace Order318
def rule := Lift.literal 153 [10, 22, 34, 46, 58, 69, 70, 71, 75, 76, 77, 81, 82, 85, 87, 90, 91, 92, 93, 94, 96, 98, 108, 110, 111, 112, 113, 116, 123, 124, 126, 128, 129, 134, 135, 140, 141, 143, 146, 148, 149, 150, 151, 152]
def split : Second.Split 10 := ⟨3,1,10,4,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00000000000000000100000100200000100000000100200300400000000100200300400000000100000100000000100200300400500600000100200000000000000100000100200300400500600700800900000100000100000000000000000100200000100000100200000000100200300000000000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 76, 77, 81, 82, 85, 87, 90, 91, 92, 93, 94, 96, 98, 108, 110, 111, 112, 113, 116, 123, 124, 126, 128, 129, 134, 135, 140, 141, 143, 146, 148, 149, 150, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 76, 77, 81, 82, 85, 87, 90, 91, 92, 93, 94, 96, 98, 108, 110, 111, 112, 113, 116, 123, 124, 126, 128, 129, 134, 135, 140, 141, 143, 146, 148, 149, 150, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 6229 (start 17) gridOrder318 := runOrder318

theorem grid : Lift.gate 154 13 17 frame split 48159
    (Carrier.stop 154 schedule gridOrder318) = true := by decide +kernel

theorem entered : Lift.Entry rule 48159 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,42,41⟩ 153 17 48159
    (Carrier.stop 154 schedule gridOrder318) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48159 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48159 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 71, 75, 76, 77, 81, 82, 85, 87, 90, 91, 92, 93, 94, 96, 98, 108, 110, 111, 112, 113, 116, 123, 124, 126, 128, 129, 134, 135, 140, 141, 143, 146, 148, 149, 150, 151, 152]

theorem transferred : RawEntry witness split 48159 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48159 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48159 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48159) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48159+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48159) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48159 frame ∧
      Highway (fun i => orbit v (48159+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order318
