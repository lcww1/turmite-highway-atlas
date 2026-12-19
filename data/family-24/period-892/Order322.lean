import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder322 171 0xb00c00d00000100200000100200000100200000100000000000000100200000100000100200000000100200300400000100000100000100000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 8459
#last_grid gridOrder322 runOrder322

namespace Order322
def rule := Lift.literal 170 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 167]
def split : Second.Split 10 := ⟨4,6,7,3,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-14),.east⟩
def schedule := 0xb00c00d00000100200000100200000100200000100000000000000100200000100000100200000000100200300400000100000100000100000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 8459 (start 21) gridOrder322 := runOrder322

theorem grid : Lift.gate 171 17 21 frame split 66088
    (Carrier.stop 171 schedule gridOrder322) = true := by decide +kernel

theorem entered : Lift.Entry rule 66088 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,51,42⟩ 170 21 66088
    (Carrier.stop 171 schedule gridOrder322) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66088 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66088 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 135, 137, 139, 144, 145, 148, 150, 153, 154, 155, 156, 158, 161, 164, 167]

theorem transferred : RawEntry witness split 66088 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66088 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66088 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=66088) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66088+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=66088) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66088 frame ∧
      Highway (fun i => orbit v (66088+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order322
