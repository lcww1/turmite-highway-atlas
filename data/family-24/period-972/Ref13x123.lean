import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x123 259 0xc00d00e00f01001101201301400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000100200000100000100200300000000000100000100000100000000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000100200000100000100200300000000000100000100000100000000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 9996
#last_grid gridRef13x123 runRef13x123

namespace Ref13x123
def rule := Lift.literal 258 [11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 85, 87, 89, 90, 91, 95, 97, 100, 102, 104, 117, 130, 143, 156, 169, 182, 183, 186, 188, 189, 191, 193, 195, 196, 197, 201, 203, 206, 208, 210, 223, 236, 249]
def split : Second.Split 11 := ⟨7,9,8,1,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,24),.west⟩
def schedule := 0xc00d00e00f01001101201301400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000100200000100000100200300000000000100000100000100000000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000100200000100000100200300000000000100000100000100000000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 259 schedule :=
  Lift.checked (k:=258) (rs:=[11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 85, 87, 89, 90, 91, 95, 97, 100, 102, 104, 117, 130, 143, 156, 169, 182, 183, 186, 188, 189, 191, 193, 195, 196, 197, 201, 203, 206, 208, 210, 223, 236, 249]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=258) (rs:=[11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 85, 87, 89, 90, 91, 95, 97, 100, 102, 104, 117, 130, 143, 156, 169, 182, 183, 186, 188, 189, 191, 193, 195, 196, 197, 201, 203, 206, 208, 210, 223, 236, 249]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 259 schedule 9996 (start 20) gridRef13x123 := runRef13x123

theorem grid : Lift.gate 259 15 20 frame split 83556
    (Carrier.stop 259 schedule gridRef13x123) = true := by decide +kernel

theorem entered : Lift.Entry rule 83556 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,41,46⟩ 258 20 83556
    (Carrier.stop 259 schedule gridRef13x123) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83556 ≤ 258 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83556 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 85, 87, 89, 90, 91, 95, 97, 100, 102, 104]

theorem transferred : RawEntry witness split 83556 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83556 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83556 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83556) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83556+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83556) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 258 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83556 frame ∧
      Highway (fun i => orbit v (83556+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=258) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x123
