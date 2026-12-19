import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x181 247 0xc00d00e00f01001100000100000000000000100200000000100000000000000100000100000100000100000000000000100200000100000000100200300000100000000000100200300400500600000100000000000100000000000100200000000000100000100200300000000100200000100200300000100000000100000000000100200300000100000100000100000000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 11013
#last_grid gridRef13x181 runRef13x181

namespace Ref13x181
def rule := Lift.literal 246 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 149, 150, 152, 154, 156, 160, 161, 162, 164, 165, 167, 171, 174, 175, 179, 181, 182, 183, 186, 187, 188, 190, 191, 192, 194, 201, 202, 203, 205, 209, 210, 212, 215, 216, 217, 218, 220, 222, 224, 226, 227, 228, 229, 231, 232, 235, 236, 237, 238, 240]
def split : Second.Split 11 := ⟨1,5,1,7,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(26,-10),.east⟩
def schedule := 0xc00d00e00f01001100000100000000000000100200000000100000000000000100000100000100000100000000000000100200000100000000100200300000100000000000100200300400500600000100000000000100000000000100200000000000100000100200300000000100200000100200300000100000000100000000000100200300000100000100000100000000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 149, 150, 152, 154, 156, 160, 161, 162, 164, 165, 167, 171, 174, 175, 179, 181, 182, 183, 186, 187, 188, 190, 191, 192, 194, 201, 202, 203, 205, 209, 210, 212, 215, 216, 217, 218, 220, 222, 224, 226, 227, 228, 229, 231, 232, 235, 236, 237, 238, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=246) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 149, 150, 152, 154, 156, 160, 161, 162, 164, 165, 167, 171, 174, 175, 179, 181, 182, 183, 186, 187, 188, 190, 191, 192, 194, 201, 202, 203, 205, 209, 210, 212, 215, 216, 217, 218, 220, 222, 224, 226, 227, 228, 229, 231, 232, 235, 236, 237, 238, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 11013 (start 29) gridRef13x181 := runRef13x181

theorem grid : Lift.gate 247 25 29 frame split 91852
    (Carrier.stop 247 schedule gridRef13x181) = true := by decide +kernel

theorem entered : Lift.Entry rule 91852 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-23,54,44⟩ 246 29 91852
    (Carrier.stop 247 schedule gridRef13x181) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91852 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91852 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 149, 150, 152, 154, 156, 160, 161, 162, 164, 165, 167, 171, 174, 175, 179, 181, 182, 183, 186, 187, 188, 190, 191, 192, 194, 201, 202, 203, 205, 209, 210, 212, 215, 216, 217, 218, 220, 222, 224, 226, 227, 228, 229, 231, 232, 235, 236, 237, 238, 240]

theorem transferred : RawEntry witness split 91852 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91852 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91852 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=91852) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91852+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=91852) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91852 frame ∧
      Highway (fun i => orbit v (91852+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x181
