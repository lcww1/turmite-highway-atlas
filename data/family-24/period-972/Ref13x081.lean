import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x081 175 0xc00d00000100200300000100000100200300000100000000100000100200000100200300000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 13 "" 16384 3809
#last_grid gridRef13x081 runRef13x081

namespace Ref13x081
def rule := Lift.literal 174 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 159, 160, 162, 166, 168, 172]
def split : Second.Split 11 := ⟨8,3,2,0,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00000100200300000100000100200300000100000000100000100200000100200300000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 159, 160, 162, 166, 168, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 159, 160, 162, 166, 168, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 3809 (start 13) gridRef13x081 := runRef13x081

theorem grid : Lift.gate 175 13 13 frame split 35719
    (Carrier.stop 175 schedule gridRef13x081) = true := by decide +kernel

theorem entered : Lift.Entry rule 35719 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-20,33,34⟩ 174 13 35719
    (Carrier.stop 175 schedule gridRef13x081) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35719 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35719 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 159, 160, 162, 166, 168, 172]

theorem transferred : RawEntry witness split 35719 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35719 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35719 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=35719) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35719+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=35719) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35719 frame ∧
      Highway (fun i => orbit v (35719+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x081
