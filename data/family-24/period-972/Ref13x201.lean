import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x201 181 0xc00000100000000000000100000000100000000000000000100200300400500600000100200000100200300400500000100200300000000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 4071
#last_grid gridRef13x201 runRef13x201

namespace Ref13x201
def rule := Lift.literal 180 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 155, 158, 165, 166, 167, 168, 169, 171, 172, 174, 175, 176, 177, 179]
def split : Second.Split 11 := ⟨7,3,2,1,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000100000000000000100000000100000000000000000100200300400500600000100200000100200300400500000100200300000000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 155, 158, 165, 166, 167, 168, 169, 171, 172, 174, 175, 176, 177, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 155, 158, 165, 166, 167, 168, 169, 171, 172, 174, 175, 176, 177, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 4071 (start 11) gridRef13x201 := runRef13x201

theorem grid : Lift.gate 181 13 11 frame split 36175
    (Carrier.stop 181 schedule gridRef13x201) = true := by decide +kernel

theorem entered : Lift.Entry rule 36175 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,32,34⟩ 180 11 36175
    (Carrier.stop 181 schedule gridRef13x201) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36175 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36175 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 155, 158, 165, 166, 167, 168, 169, 171, 172, 174, 175, 176, 177, 179]

theorem transferred : RawEntry witness split 36175 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36175 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36175 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36175) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36175+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36175) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36175 frame ∧
      Highway (fun i => orbit v (36175+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x201
