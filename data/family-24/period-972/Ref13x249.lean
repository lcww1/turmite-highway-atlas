import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x249 151 0xc00d00000000100200300000100000000100200300000000000100200300000000100200300000000100000100200300400000100200300400500600700800900a00b00000000000100000100000100200000000000000000000100200000000000100200300000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 3329
#last_grid gridRef13x249 runRef13x249

namespace Ref13x249
def rule := Lift.literal 150 [11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 143, 147, 148]
def split : Second.Split 11 := ⟨6,9,2,2,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xc00d00000000100200300000100000000100200300000000000100200300000000100200300000000100000100200300400000100200300400500600700800900a00b00000000000100000100000100200000000000000000000100200000000000100200300000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 143, 147, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 143, 147, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 3329 (start 14) gridRef13x249 := runRef13x249

theorem grid : Lift.gate 151 13 14 frame split 30579
    (Carrier.stop 151 schedule gridRef13x249) = true := by decide +kernel

theorem entered : Lift.Entry rule 30579 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,31,28⟩ 150 14 30579
    (Carrier.stop 151 schedule gridRef13x249) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30579 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30579 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 143, 147, 148]

theorem transferred : RawEntry witness split 30579 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30579 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30579 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=30579) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30579+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=30579) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30579 frame ∧
      Highway (fun i => orbit v (30579+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x249
