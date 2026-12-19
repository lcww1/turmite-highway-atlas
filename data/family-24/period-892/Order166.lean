import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder166 171 0xb00c00000100200300400000100200300000000100200300000100200300400500000100000100200000000000100000100000000100000100000100200000000100200000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 4714
#last_grid gridOrder166 runOrder166

namespace Order166
def rule := Lift.literal 170 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 121, 122, 123, 125, 128, 129, 132, 134, 136, 137, 139, 141, 142, 143, 146, 148, 154, 158, 159, 163, 168]
def split : Second.Split 10 := ⟨1,6,1,6,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00c00000100200300400000100200300000000100200300000100200300400500000100000100200000000000100000100000000100000100000100200000000100200000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 121, 122, 123, 125, 128, 129, 132, 134, 136, 137, 139, 141, 142, 143, 146, 148, 154, 158, 159, 163, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 121, 122, 123, 125, 128, 129, 132, 134, 136, 137, 139, 141, 142, 143, 146, 148, 154, 158, 159, 163, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 4714 (start 16) gridOrder166 := runOrder166

theorem grid : Lift.gate 171 20 16 frame split 40462
    (Carrier.stop 171 schedule gridOrder166) = true := by decide +kernel

theorem entered : Lift.Entry rule 40462 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-17,38,36⟩ 170 16 40462
    (Carrier.stop 171 schedule gridOrder166) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40462 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40462 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 121, 122, 123, 125, 128, 129, 132, 134, 136, 137, 139, 141, 142, 143, 146, 148, 154, 158, 159, 163, 168]

theorem transferred : RawEntry witness split 40462 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40462 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40462 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40462) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40462+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40462) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40462 frame ∧
      Highway (fun i => orbit v (40462+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order166
