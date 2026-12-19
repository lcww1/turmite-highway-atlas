import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x125 218 0xc00d00e00f00000000100200000100200300000100000000000000100000000100200300000100200300400000100200000100200000000000100000000000100200300400000100000000100000000100000100200300000000000100200300400500600700800900000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 10114
#last_grid gridRef13x125 runRef13x125

namespace Ref13x125
def rule := Lift.literal 217 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 157, 158, 159, 163, 165, 166, 168, 169, 171, 176, 177, 178, 180, 181, 182, 185, 188, 193, 197, 198, 200, 201, 202, 203, 205, 209, 212, 213]
def split : Second.Split 11 := ⟨7,9,6,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00e00f00000000100200000100200300000100000000000000100000000100200300000100200300400000100200000100200000000000100000000000100200300400000100000000100000000100000100200300000000000100200300400500600700800900000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 157, 158, 159, 163, 165, 166, 168, 169, 171, 176, 177, 178, 180, 181, 182, 185, 188, 193, 197, 198, 200, 201, 202, 203, 205, 209, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=217) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 157, 158, 159, 163, 165, 166, 168, 169, 171, 176, 177, 178, 180, 181, 182, 185, 188, 193, 197, 198, 200, 201, 202, 203, 205, 209, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 10114 (start 19) gridRef13x125 := runRef13x125

theorem grid : Lift.gate 218 13 19 frame split 56017
    (Carrier.stop 218 schedule gridRef13x125) = true := by decide +kernel

theorem entered : Lift.Entry rule 56017 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,41,34⟩ 217 19 56017
    (Carrier.stop 218 schedule gridRef13x125) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56017 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56017 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 157, 158, 159, 163, 165, 166, 168, 169, 171, 176, 177, 178, 180, 181, 182, 185, 188, 193, 197, 198, 200, 201, 202, 203, 205, 209, 212, 213]

theorem transferred : RawEntry witness split 56017 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56017 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56017 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56017) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56017+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56017) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56017 frame ∧
      Highway (fun i => orbit v (56017+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x125
