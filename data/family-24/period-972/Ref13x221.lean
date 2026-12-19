import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x221 215 0xc00000100000000000000000100200000100200300000100200300000100000100200300000000100200300000100200300400000000000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 12845
#last_grid gridRef13x221 runRef13x221

namespace Ref13x221
def rule := Lift.literal 214 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 194, 196, 200, 204, 207, 208, 209, 210, 211, 213]
def split : Second.Split 11 := ⟨1,8,5,7,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000100000000000000000100200000100200300000100200300000100000100200300000000100200300000100200300400000000000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 194, 196, 200, 204, 207, 208, 209, 210, 211, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=214) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 194, 196, 200, 204, 207, 208, 209, 210, 211, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 12845 (start 23) gridRef13x221 := runRef13x221

theorem grid : Lift.gate 215 13 23 frame split 67395
    (Carrier.stop 215 schedule gridRef13x221) = true := by decide +kernel

theorem entered : Lift.Entry rule 67395 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,47,34⟩ 214 23 67395
    (Carrier.stop 215 schedule gridRef13x221) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67395 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67395 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 194, 196, 200, 204, 207, 208, 209, 210, 211, 213]

theorem transferred : RawEntry witness split 67395 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67395 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67395 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=67395) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67395+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=67395) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67395 frame ∧
      Highway (fun i => orbit v (67395+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x221
