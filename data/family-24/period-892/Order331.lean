import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder331 186 0xb00c00000000100000000000100200000100200000100200000000000000000000000000000100000000000100200000100000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100000000100000100000000100200300000000100000100000100200300000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 3168
#last_grid gridOrder331 runOrder331

namespace Order331
def rule := Lift.literal 185 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 145, 152, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 172, 175, 178, 179, 180, 182, 183]
def split : Second.Split 10 := ⟨3,3,1,4,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00c00000000100000000000100200000100200000100200000000000000000000000000000100000000000100200000100000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100000000100000100000000100200300000000100000100000100200300000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 145, 152, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 172, 175, 178, 179, 180, 182, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 145, 152, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 172, 175, 178, 179, 180, 182, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3168 (start 11) gridOrder331 := runOrder331

theorem grid : Lift.gate 186 20 11 frame split 28254
    (Carrier.stop 186 schedule gridOrder331) = true := by decide +kernel

theorem entered : Lift.Entry rule 28254 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,30,31⟩ 185 11 28254
    (Carrier.stop 186 schedule gridOrder331) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28254 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28254 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 145, 152, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 172, 175, 178, 179, 180, 182, 183]

theorem transferred : RawEntry witness split 28254 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28254 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28254 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28254) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28254+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28254) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28254 frame ∧
      Highway (fun i => orbit v (28254+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order331
