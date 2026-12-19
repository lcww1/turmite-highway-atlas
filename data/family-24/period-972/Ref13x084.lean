import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x084 151 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 3750
#last_grid gridRef13x084 runRef13x084

namespace Ref13x084
def rule := Lift.literal 150 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 83, 84, 86, 87, 89, 90, 94, 95, 96, 97, 98, 102, 104, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨0,7,0,8,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,11),.north⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 83, 84, 86, 87, 89, 90, 94, 95, 96, 97, 98, 102, 104, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 83, 84, 86, 87, 89, 90, 94, 95, 96, 97, 98, 102, 104, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 3750 (start 20) gridRef13x084 := runRef13x084

theorem grid : Lift.gate 151 13 20 frame split 32551
    (Carrier.stop 151 schedule gridRef13x084) = true := by decide +kernel

theorem entered : Lift.Entry rule 32551 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,36,28⟩ 150 20 32551
    (Carrier.stop 151 schedule gridRef13x084) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32551 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32551 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 83, 84, 86, 87, 89, 90, 94, 95, 96, 97, 98, 102, 104, 105]

theorem transferred : RawEntry witness split 32551 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32551 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32551 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32551) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32551+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32551) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32551 frame ∧
      Highway (fun i => orbit v (32551+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x084
