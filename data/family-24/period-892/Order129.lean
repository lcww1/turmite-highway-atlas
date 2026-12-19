import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder129 177 0xb00c00d00e00000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400000000100200300000000000100200000000100000100000000100000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 6427
#last_grid gridOrder129 runOrder129

namespace Order129
def rule := Lift.literal 176 [10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 158, 169, 170, 172]
def split : Second.Split 10 := ⟨6,6,2,1,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xb00c00d00e00000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400000000100200300000000000100200000000100000100000000100000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 158, 169, 170, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=176) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 158, 169, 170, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 6427 (start 19) gridOrder129 := runOrder129

theorem grid : Lift.gate 177 23 19 frame split 53991
    (Carrier.stop 177 schedule gridOrder129) = true := by decide +kernel

theorem entered : Lift.Entry rule 53991 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,36,44⟩ 176 19 53991
    (Carrier.stop 177 schedule gridOrder129) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53991 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53991 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 79, 81, 83, 84, 87, 88, 89, 93, 94, 99]

theorem transferred : RawEntry witness split 53991 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53991 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53991 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53991) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53991+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53991) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53991 frame ∧
      Highway (fun i => orbit v (53991+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order129
