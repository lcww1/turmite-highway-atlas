import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x485 207 0xc00000000100000000000100000000000000100000100200300000100000000100200000100200000100200300400500600000000100200000100200300400500000100000100000000000100000000000000000100000100200000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 11972
#last_grid gridRef13x485 runRef13x485

namespace Ref13x485
def rule := Lift.literal 206 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 161, 163, 169, 172, 173, 180, 183, 186, 187, 189, 193, 195, 196, 197, 198, 200, 201, 202, 204, 205]
def split : Second.Split 11 := ⟨4,9,6,4,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00000000100000000000100000000000000100000100200300000100000000100200000100200000100200300400500600000000100200000100200300400500000100000100000000000100000000000000000100000100200000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 161, 163, 169, 172, 173, 180, 183, 186, 187, 189, 193, 195, 196, 197, 198, 200, 201, 202, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=206) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 161, 163, 169, 172, 173, 180, 183, 186, 187, 189, 193, 195, 196, 197, 198, 200, 201, 202, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 11972 (start 20) gridRef13x485 := runRef13x485

theorem grid : Lift.gate 207 14 20 frame split 72801
    (Carrier.stop 207 schedule gridRef13x485) = true := by decide +kernel

theorem entered : Lift.Entry rule 72801 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-22,46,37⟩ 206 20 72801
    (Carrier.stop 207 schedule gridRef13x485) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72801 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72801 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 161, 163, 169, 172, 173, 180, 183, 186, 187, 189, 193, 195, 196, 197, 198, 200, 201, 202, 204, 205]

theorem transferred : RawEntry witness split 72801 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72801 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72801 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=72801) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72801+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=72801) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72801 frame ∧
      Highway (fun i => orbit v (72801+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x485
