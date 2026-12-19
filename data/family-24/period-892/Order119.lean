import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder119 172 0xb00000000100000000100000100000100000000000100200300400500000000000000000100000100200000100000100200000100200300000100000100200300400500000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 4102
#last_grid gridOrder119 runOrder119

namespace Order119
def rule := Lift.literal 171 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 132, 134, 138, 141, 143, 146, 148, 149, 150, 151, 152, 158, 159, 160, 162, 164, 166, 167, 169, 170]
def split : Second.Split 10 := ⟨6,7,1,1,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00000000100000000100000100000100000000000100200300400500000000000000000100000100200000100000100200000100200300000100000100200300400500000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 132, 134, 138, 141, 143, 146, 148, 149, 150, 151, 152, 158, 159, 160, 162, 164, 166, 167, 169, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=171) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 132, 134, 138, 141, 143, 146, 148, 149, 150, 151, 152, 158, 159, 160, 162, 164, 166, 167, 169, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 4102 (start 12) gridOrder119 := runOrder119

theorem grid : Lift.gate 172 23 12 frame split 38086
    (Carrier.stop 172 schedule gridOrder119) = true := by decide +kernel

theorem entered : Lift.Entry rule 38086 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,31,42⟩ 171 12 38086
    (Carrier.stop 172 schedule gridOrder119) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38086 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38086 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 132, 134, 138, 141, 143, 146, 148, 149, 150, 151, 152, 158, 159, 160, 162, 164, 166, 167, 169, 170]

theorem transferred : RawEntry witness split 38086 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38086 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38086 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38086) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38086+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38086) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38086 frame ∧
      Highway (fun i => orbit v (38086+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order119
