import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder233 149 0xb00000000100200000100200300000000100200300400500000000000100000000100000000100200300000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 1994
#last_grid gridOrder233 runOrder233

namespace Order233
def rule := Lift.literal 148 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 127, 128, 130, 131, 132, 138, 139, 143, 146, 147]
def split : Second.Split 10 := ⟨5,5,8,2,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xb00000000100200000100200300000000100200300400500000000000100000000100000000100200300000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 127, 128, 130, 131, 132, 138, 139, 143, 146, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 127, 128, 130, 131, 132, 138, 139, 143, 146, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 1994 (start 14) gridOrder233 := runOrder233

theorem grid : Lift.gate 149 13 14 frame split 18933
    (Carrier.stop 149 schedule gridOrder233) = true := by decide +kernel

theorem entered : Lift.Entry rule 18933 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,25,26⟩ 148 14 18933
    (Carrier.stop 149 schedule gridOrder233) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18933 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18933 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 127, 128, 130, 131, 132, 138, 139, 143, 146, 147]

theorem transferred : RawEntry witness split 18933 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18933 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18933 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18933) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18933+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18933) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18933 frame ∧
      Highway (fun i => orbit v (18933+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order233
