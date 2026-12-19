import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x206 181 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 4011
#last_grid gridRef13x206 runRef13x206

namespace Ref13x206
def rule := Lift.literal 180 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨1,7,2,7,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=180) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 4011 (start 23) gridRef13x206 := runRef13x206

theorem grid : Lift.gate 181 13 23 frame split 45259
    (Carrier.stop 181 schedule gridRef13x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 45259 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,39,39⟩ 180 23 45259
    (Carrier.stop 181 schedule gridRef13x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45259 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45259 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105]

theorem transferred : RawEntry witness split 45259 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45259 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45259 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45259) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45259+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45259) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45259 frame ∧
      Highway (fun i => orbit v (45259+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x206
