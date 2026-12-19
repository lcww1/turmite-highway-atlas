import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x503 151 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000000000100200300000000000100200000000100000000000000000000000000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 4619
#last_grid gridRef13x503 runRef13x503

namespace Ref13x503
def rule := Lift.literal 150 [11, 24, 37, 50, 63, 75, 76, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 95, 99, 100, 101, 104, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨4,8,0,4,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-4),.east⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000000000100200300000000000100200000000100000000000000000000000000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 95, 99, 100, 101, 104, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 95, 99, 100, 101, 104, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 4619 (start 16) gridRef13x503 := runRef13x503

theorem grid : Lift.gate 151 20 16 frame split 34272
    (Carrier.stop 151 schedule gridRef13x503) = true := by decide +kernel

theorem entered : Lift.Entry rule 34272 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-12,28,33⟩ 150 16 34272
    (Carrier.stop 151 schedule gridRef13x503) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34272 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34272 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93, 94, 95, 99, 100, 101, 104, 105]

theorem transferred : RawEntry witness split 34272 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34272 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34272 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34272) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34272+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34272) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34272 frame ∧
      Highway (fun i => orbit v (34272+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x503
