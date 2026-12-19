import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry13x265 228 0xc00d00000000000000100200300400500000100200000000000100200300400500000000100000100200000100000100200300000000100000100000000000100000000000000100200300000000100200300000100000000100000000100200300000100200300400000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 15894
#last_grid gridCarry13x265 runCarry13x265

namespace Carry13x265
def rule := Lift.literal 227 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 86, 87, 88, 89, 93, 94, 95, 97, 98, 101, 102, 104, 105, 114, 115, 117, 121, 122, 123, 128, 129, 131, 133, 138, 139, 141, 142, 148, 156, 157, 162, 166, 167, 169, 170, 172, 176, 177, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 197, 199, 202, 204, 205, 211, 212, 213, 216, 222, 223, 224, 225]
def split : Second.Split 11 := ⟨0,0,11,8,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(34,-5),.north⟩
def schedule := 0xc00d00000000000000100200300400500000100200000000000100200300400500000000100000100200000100000100200300000000100000100000000000100000000000000100200300000000100200300000100000000100000000100200300000100200300400000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 86, 87, 88, 89, 93, 94, 95, 97, 98, 101, 102, 104, 105, 114, 115, 117, 121, 122, 123, 128, 129, 131, 133, 138, 139, 141, 142, 148, 156, 157, 162, 166, 167, 169, 170, 172, 176, 177, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 197, 199, 202, 204, 205, 211, 212, 213, 216, 222, 223, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=227) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 86, 87, 88, 89, 93, 94, 95, 97, 98, 101, 102, 104, 105, 114, 115, 117, 121, 122, 123, 128, 129, 131, 133, 138, 139, 141, 142, 148, 156, 157, 162, 166, 167, 169, 170, 172, 176, 177, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 197, 199, 202, 204, 205, 211, 212, 213, 216, 222, 223, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 15894 (start 23) gridCarry13x265 := runCarry13x265

theorem grid : Lift.gate 228 36 23 frame split 115283
    (Carrier.stop 228 schedule gridCarry13x265) = true := by decide +kernel

theorem entered : Lift.Entry rule 115283 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-32,58,52⟩ 227 23 115283
    (Carrier.stop 228 schedule gridCarry13x265) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115283 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115283 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 86, 87, 88, 89, 93, 94, 95, 97, 98, 101, 102, 104, 105, 114, 115, 117, 121, 122, 123, 128, 129, 131, 133, 138, 139, 141, 142, 148, 156, 157, 162, 166, 167, 169, 170, 172, 176, 177, 181, 182, 183, 184, 186, 187, 188, 190, 192, 193, 197, 199, 202, 204, 205, 211, 212, 213, 216, 222, 223, 224, 225]

theorem transferred : RawEntry witness split 115283 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115283 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115283 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=115283) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115283+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=115283) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115283 frame ∧
      Highway (fun i => orbit v (115283+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry13x265
