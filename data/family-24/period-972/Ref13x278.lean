import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x278 121 0xc00d00e00000100200300400500600700800900a00b00000000100200000100000100200000000100200300400000000100000100200300400500600700000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 2191
#last_grid gridRef13x278 runRef13x278

namespace Ref13x278
def rule := Lift.literal 120 [11, 24, 37, 50, 63, 75, 76, 77, 79, 87, 89, 90, 95, 96, 99, 101, 104, 105, 117]
def split : Second.Split 11 := ⟨2,3,2,6,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-18),.east⟩
def schedule := 0xc00d00e00000100200300400500600700800900a00b00000000100200000100000100200000000100200300400000000100000100200300400500600700000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 121 schedule :=
  Lift.checked (k:=120) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 87, 89, 90, 95, 96, 99, 101, 104, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=120) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 87, 89, 90, 95, 96, 99, 101, 104, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 121 schedule 2191 (start 17) gridRef13x278 := runRef13x278

theorem grid : Lift.gate 121 15 17 frame split 27792
    (Carrier.stop 121 schedule gridRef13x278) = true := by decide +kernel

theorem entered : Lift.Entry rule 27792 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,33,32⟩ 120 17 27792
    (Carrier.stop 121 schedule gridRef13x278) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27792 ≤ 120 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27792 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 79, 87, 89, 90, 95, 96, 99, 101, 104, 105]

theorem transferred : RawEntry witness split 27792 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27792 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27792 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27792) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27792+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27792) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 120 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27792 frame ∧
      Highway (fun i => orbit v (27792+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=120) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x278
