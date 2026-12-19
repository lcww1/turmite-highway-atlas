import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder002 153 0xb00000100000100200300400500000100200300400500600700800000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000100200000100200300000100200300000100200300000100000100000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 3273
#last_grid gridOrder002 runOrder002

namespace Order002
def rule := Lift.literal 152 [10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 143, 149, 151]
def split : Second.Split 10 := ⟨0,0,2,7,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,21),.west⟩
def schedule := 0xb00000100000100200300400500000100200300400500600700800000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000100200000100200300000100200300000100200300000100000100000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 143, 149, 151]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=152) (rs:=[10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 143, 149, 151]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 3273 (start 19) gridOrder002 := runOrder002

theorem grid : Lift.gate 153 15 19 frame split 34534
    (Carrier.stop 153 schedule gridOrder002) = true := by decide +kernel

theorem entered : Lift.Entry rule 34534 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,30,37⟩ 152 19 34534
    (Carrier.stop 153 schedule gridOrder002) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34534 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34534 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 151 [10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 143, 149, 151]

theorem transferred : RawEntry witness split 34534 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34534 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34534 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=34534) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34534+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=34534) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34534 frame ∧
      Highway (fun i => orbit v (34534+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order002
