import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x239 129 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100000000000100000000100000100200300000000000000000100000100000000000000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2151
#last_grid gridRef13x239 runRef13x239

namespace Ref13x239
def rule := Lift.literal 128 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 95, 97, 98, 100, 101, 102, 104, 117]
def split : Second.Split 11 := ⟨1,9,11,7,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100000000000100000000100000100200300000000000000000100000100000000000000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 95, 97, 98, 100, 101, 102, 104, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=128) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 95, 97, 98, 100, 101, 102, 104, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 2151 (start 12) gridRef13x239 := runRef13x239

theorem grid : Lift.gate 129 13 12 frame split 18343
    (Carrier.stop 129 schedule gridRef13x239) = true := by decide +kernel

theorem entered : Lift.Entry rule 18343 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,24,25⟩ 128 12 18343
    (Carrier.stop 129 schedule gridRef13x239) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18343 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18343 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 95, 97, 98, 100, 101, 102, 104]

theorem transferred : RawEntry witness split 18343 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18343 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18343 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18343) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18343+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18343) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18343 frame ∧
      Highway (fun i => orbit v (18343+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x239
