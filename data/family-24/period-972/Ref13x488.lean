import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x488 251 0xc00d00000100000000100200300400000100000000100000100200300000100000000000100200000000000100200300400500000000000000100200000000100000000000000000000100000100200000100200000000000000100000100000100200000100200300400000100200000000100200000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 11992
#last_grid gridRef13x488 runRef13x488

namespace Ref13x488
def rule := Lift.literal 250 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 175, 176, 179, 184, 187, 189, 191, 192, 193, 194, 197, 200, 202, 203, 204, 205, 206, 207, 209, 210, 213, 214, 215, 216, 222, 223, 224, 227, 228, 229, 231, 235, 237, 238, 240, 245, 246, 248]
def split : Second.Split 11 := ⟨4,9,3,4,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00d00000100000000100200300400000100000000100000100200300000100000000000100200000000000100200300400500000000000000100200000000100000000000000000000100000100200000100200000000000000100000100000100200000100200300400000100200000000100200000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 175, 176, 179, 184, 187, 189, 191, 192, 193, 194, 197, 200, 202, 203, 204, 205, 206, 207, 209, 210, 213, 214, 215, 216, 222, 223, 224, 227, 228, 229, 231, 235, 237, 238, 240, 245, 246, 248]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 175, 176, 179, 184, 187, 189, 191, 192, 193, 194, 197, 200, 202, 203, 204, 205, 206, 207, 209, 210, 213, 214, 215, 216, 222, 223, 224, 227, 228, 229, 231, 235, 237, 238, 240, 245, 246, 248]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 11992 (start 25) gridRef13x488 := runRef13x488

theorem grid : Lift.gate 251 18 25 frame split 103014
    (Carrier.stop 251 schedule gridRef13x488) = true := by decide +kernel

theorem entered : Lift.Entry rule 103014 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-23,43,54⟩ 250 25 103014
    (Carrier.stop 251 schedule gridRef13x488) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103014 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103014 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 248 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 175, 176, 179, 184, 187, 189, 191, 192, 193, 194, 197, 200, 202, 203, 204, 205, 206, 207, 209, 210, 213, 214, 215, 216, 222, 223, 224, 227, 228, 229, 231, 235, 237, 238, 240, 245, 246, 248]

theorem transferred : RawEntry witness split 103014 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103014 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103014 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=103014) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103014+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=103014) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103014 frame ∧
      Highway (fun i => orbit v (103014+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x488
