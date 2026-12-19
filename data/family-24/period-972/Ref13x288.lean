import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x288 155 0xc00d00000100000000100200000100000000100000000100000000000000000000100200000100000000000000000000000100000100000000100000000100200000100000100000000000100000100200300000100200300400500000000100000100200000000000000100200300400500600000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 3693
#last_grid gridRef13x288 runRef13x288

namespace Ref13x288
def rule := Lift.literal 154 [11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 87, 90, 92, 93, 99, 103, 105, 106, 107, 109, 111, 114, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 150, 152]
def split : Second.Split 11 := ⟨6,5,11,2,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00000100000000100200000100000000100000000100000000000000000000100200000100000000000000000000000100000100000000100000000100200000100000100000000000100000100200300000100200300400500000000100000100200000000000000100200300400500600000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 87, 90, 92, 93, 99, 103, 105, 106, 107, 109, 111, 114, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 150, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 87, 90, 92, 93, 99, 103, 105, 106, 107, 109, 111, 114, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 150, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 3693 (start 12) gridRef13x288 := runRef13x288

theorem grid : Lift.gate 155 13 12 frame split 35287
    (Carrier.stop 155 schedule gridRef13x288) = true := by decide +kernel

theorem entered : Lift.Entry rule 35287 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,31,33⟩ 154 12 35287
    (Carrier.stop 155 schedule gridRef13x288) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35287 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35287 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 87, 90, 92, 93, 99, 103, 105, 106, 107, 109, 111, 114, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 150, 152]

theorem transferred : RawEntry witness split 35287 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35287 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35287 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=35287) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35287+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=35287) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35287 frame ∧
      Highway (fun i => orbit v (35287+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x288
