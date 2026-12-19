import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x246 222 0xc00000000100200000000100000100000000000100200300000100200000100000100200300400500600000100200300000100200300400000100000100000100000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 14999
#last_grid gridRef13x246 runRef13x246

namespace Ref13x246
def rule := Lift.literal 221 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 180, 182, 184, 189, 193, 200, 202, 205, 209, 210, 211, 213, 215, 216, 219, 220]
def split : Second.Split 11 := ⟨6,9,5,2,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000000100200000000100000100000000000100200300000100200000100000100200300400500600000100200300000100200300400000100000100000100000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 180, 182, 184, 189, 193, 200, 202, 205, 209, 210, 211, 213, 215, 216, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=221) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 180, 182, 184, 189, 193, 200, 202, 205, 209, 210, 211, 213, 215, 216, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 14999 (start 21) gridRef13x246 := runRef13x246

theorem grid : Lift.gate 222 13 21 frame split 78231
    (Carrier.stop 222 schedule gridRef13x246) = true := by decide +kernel

theorem entered : Lift.Entry rule 78231 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,45,41⟩ 221 21 78231
    (Carrier.stop 222 schedule gridRef13x246) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78231 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78231 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 180, 182, 184, 189, 193, 200, 202, 205, 209, 210, 211, 213, 215, 216, 219, 220]

theorem transferred : RawEntry witness split 78231 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78231 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78231 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78231) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78231+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78231) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78231 frame ∧
      Highway (fun i => orbit v (78231+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x246
