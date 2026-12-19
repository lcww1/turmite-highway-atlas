import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder164 181 0xb00c00d00e00f00000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00f00000100000100200300400500600000100000100000100000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 3639
#last_grid gridOrder164 runOrder164

namespace Order164
def rule := Lift.literal 180 [10, 22, 34, 46, 58, 70, 71, 73, 74, 75, 78, 79, 81, 83, 85, 92, 94, 110, 122, 134, 146, 158, 169, 175]
def split : Second.Split 10 := ⟨1,5,10,6,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,5),.west⟩
def schedule := 0xb00c00d00e00f00000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00f00000100000100200300400500600000100000100000100000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[10, 22, 34, 46, 58, 70, 71, 73, 74, 75, 78, 79, 81, 83, 85, 92, 94, 110, 122, 134, 146, 158, 169, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=180) (rs:=[10, 22, 34, 46, 58, 70, 71, 73, 74, 75, 78, 79, 81, 83, 85, 92, 94, 110, 122, 134, 146, 158, 169, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 3639 (start 22) gridOrder164 := runOrder164

theorem grid : Lift.gate 181 22 22 frame split 33950
    (Carrier.stop 181 schedule gridOrder164) = true := by decide +kernel

theorem entered : Lift.Entry rule 33950 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,34,32⟩ 180 22 33950
    (Carrier.stop 181 schedule gridOrder164) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33950 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33950 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [10, 22, 34, 46, 58, 70, 71, 73, 74, 75, 78, 79, 81, 83, 85, 92, 94, 110, 122, 134, 146, 158, 169, 175]

theorem transferred : RawEntry witness split 33950 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33950 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33950 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33950) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33950+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33950) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33950 frame ∧
      Highway (fun i => orbit v (33950+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order164
