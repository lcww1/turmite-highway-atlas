import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x320 161 0xc00000000000000100200300000000100200300000100200300400000000100200000100200300000100000100000000100200300000100200300400500000100200000000100200000000000000000100200300400000100000100000000100200000100200000000100200300400500600000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 4249
#last_grid gridRef13x320 runRef13x320

namespace Ref13x320
def rule := Lift.literal 160 [11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 147, 151, 152, 156, 157, 158, 159]
def split : Second.Split 11 := ⟨6,3,3,2,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,17),.west⟩
def schedule := 0xc00000000000000100200300000000100200300000100200300400000000100200000100200300000100000100000000100200300000100200300400500000100200000000100200000000000000000100200300400000100000100000000100200000100200000000100200300400500600000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 147, 151, 152, 156, 157, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 147, 151, 152, 156, 157, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 4249 (start 16) gridRef13x320 := runRef13x320

theorem grid : Lift.gate 161 16 16 frame split 38110
    (Carrier.stop 161 schedule gridRef13x320) = true := by decide +kernel

theorem entered : Lift.Entry rule 38110 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-12,31,34⟩ 160 16 38110
    (Carrier.stop 161 schedule gridRef13x320) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38110 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38110 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 147, 151, 152, 156, 157, 158, 159]

theorem transferred : RawEntry witness split 38110 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38110 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38110 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38110) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38110+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38110) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38110 frame ∧
      Highway (fun i => orbit v (38110+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x320
