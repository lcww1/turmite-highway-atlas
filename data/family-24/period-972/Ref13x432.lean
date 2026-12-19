import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x432 151 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100000000000100000100200000000100000000000100200300400500000000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2027
#last_grid gridRef13x432 runRef13x432

namespace Ref13x432
def rule := Lift.literal 150 [11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 91, 93, 94, 97, 99, 100, 101, 103, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨5,3,11,3,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100000000000100000100200000000100000000000100200300400500000000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 91, 93, 94, 97, 99, 100, 101, 103, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 91, 93, 94, 97, 99, 100, 101, 103, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 2027 (start 12) gridRef13x432 := runRef13x432

theorem grid : Lift.gate 151 13 12 frame split 22127
    (Carrier.stop 151 schedule gridRef13x432) = true := by decide +kernel

theorem entered : Lift.Entry rule 22127 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,30,26⟩ 150 12 22127
    (Carrier.stop 151 schedule gridRef13x432) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22127 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22127 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 91, 93, 94, 97, 99, 100, 101, 103, 105]

theorem transferred : RawEntry witness split 22127 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22127 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22127 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22127) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22127+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22127) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22127 frame ∧
      Highway (fun i => orbit v (22127+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x432
