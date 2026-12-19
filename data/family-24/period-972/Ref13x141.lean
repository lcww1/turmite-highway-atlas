import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x141 219 0xc00d00000100000000000000100200000100200300400500000100000100000100000100200000000100200300000000100200300400500600000100000100000100200000000000100000000100000000000000000000100000000000100000000100200000000000100000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 9246
#last_grid gridRef13x141 runRef13x141

namespace Ref13x141
def rule := Lift.literal 218 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 187, 188, 192, 193, 196, 198, 200, 202, 208, 211, 212, 213, 214, 216]
def split : Second.Split 11 := ⟨1,1,9,7,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xc00d00000100000000000000100200000100200300400500000100000100000100000100200000000100200300000000100200300400500600000100000100000100200000000000100000000100000000000000000000100000000000100000000100200000000000100000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 187, 188, 192, 193, 196, 198, 200, 202, 208, 211, 212, 213, 214, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=218) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 187, 188, 192, 193, 196, 198, 200, 202, 208, 211, 212, 213, 214, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 9246 (start 24) gridRef13x141 := runRef13x141

theorem grid : Lift.gate 219 22 24 frame split 68421
    (Carrier.stop 219 schedule gridRef13x141) = true := by decide +kernel

theorem entered : Lift.Entry rule 68421 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-22,40,49⟩ 218 24 68421
    (Carrier.stop 219 schedule gridRef13x141) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68421 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68421 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 187, 188, 192, 193, 196, 198, 200, 202, 208, 211, 212, 213, 214, 216]

theorem transferred : RawEntry witness split 68421 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68421 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68421 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68421) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68421+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68421) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68421 frame ∧
      Highway (fun i => orbit v (68421+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x141
