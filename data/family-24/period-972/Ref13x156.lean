import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x156 151 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100200300400500600000000100200000100200000000000100200000000000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 38 "" 16384 2433
#last_grid gridRef13x156 runRef13x156

namespace Ref13x156
def rule := Lift.literal 150 [11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 86, 87, 88, 91, 94, 95, 102, 103, 104, 117, 130, 143]
def split : Second.Split 11 := ⟨1,3,0,7,6,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-33,19),.west⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100200300400500600000000100200000100200000000000100200000000000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 86, 87, 88, 91, 94, 95, 102, 103, 104, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=150) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 86, 87, 88, 91, 94, 95, 102, 103, 104, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 2433 (start 38) gridRef13x156 := runRef13x156

theorem grid : Lift.gate 151 15 38 frame split 31058
    (Carrier.stop 151 schedule gridRef13x156) = true := by decide +kernel

theorem entered : Lift.Entry rule 31058 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-34,-8,41,31⟩ 150 38 31058
    (Carrier.stop 151 schedule gridRef13x156) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31058 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31058 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 86, 87, 88, 91, 94, 95, 102, 103, 104]

theorem transferred : RawEntry witness split 31058 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31058 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31058 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=31058) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31058+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=31058) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31058 frame ∧
      Highway (fun i => orbit v (31058+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x156
