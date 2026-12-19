import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder294 169 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 6612
#last_grid gridOrder294 runOrder294

namespace Order294
def rule := Lift.literal 168 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158]
def split : Second.Split 10 := ⟨5,0,2,2,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,11),.north⟩
def schedule := 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=168) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 6612 (start 16) gridOrder294 := runOrder294

theorem grid : Lift.gate 169 13 16 frame split 50623
    (Carrier.stop 169 schedule gridOrder294) = true := by decide +kernel

theorem entered : Lift.Entry rule 50623 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-24,35,37⟩ 168 16 50623
    (Carrier.stop 169 schedule gridOrder294) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50623 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50623 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99]

theorem transferred : RawEntry witness split 50623 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50623 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50623 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50623) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50623+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50623) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50623 frame ∧
      Highway (fun i => orbit v (50623+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order294
