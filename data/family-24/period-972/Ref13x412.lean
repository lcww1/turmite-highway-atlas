import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x412 232 0xc00d00e00f00000100200300000000100200300000100000100200300000000100000100000000100200000100200300000100200000000100200300400500000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 11810
#last_grid gridRef13x412 runRef13x412

namespace Ref13x412
def rule := Lift.literal 231 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 207, 209, 211, 212, 216, 218, 222, 223, 227]
def split : Second.Split 11 := ⟨5,5,7,3,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00e00f00000100200300000000100200300000100000100200300000000100000100000000100200000100200300000100200000000100200300400500000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 207, 209, 211, 212, 216, 218, 222, 223, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 207, 209, 211, 212, 216, 218, 222, 223, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 11810 (start 26) gridRef13x412 := runRef13x412

theorem grid : Lift.gate 232 14 26 frame split 66709
    (Carrier.stop 232 schedule gridRef13x412) = true := by decide +kernel

theorem entered : Lift.Entry rule 66709 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,47,33⟩ 231 26 66709
    (Carrier.stop 232 schedule gridRef13x412) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66709 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66709 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 207, 209, 211, 212, 216, 218, 222, 223, 227]

theorem transferred : RawEntry witness split 66709 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66709 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66709 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=66709) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66709+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=66709) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66709 frame ∧
      Highway (fun i => orbit v (66709+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x412
