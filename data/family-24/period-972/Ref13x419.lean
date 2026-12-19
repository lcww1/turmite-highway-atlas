import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x419 177 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300000100000000100200000100000100200300400000100000100000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 5084
#last_grid gridRef13x419 runRef13x419

namespace Ref13x419
def rule := Lift.literal 176 [11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 85, 87, 92, 94, 97, 98, 100, 104, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨3,4,11,5,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-21),.east⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300000100000000100200000100000100200300400000100000100000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 85, 87, 92, 94, 97, 98, 100, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=176) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 85, 87, 92, 94, 97, 98, 100, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 5084 (start 17) gridRef13x419 := runRef13x419

theorem grid : Lift.gate 177 14 17 frame split 55242
    (Carrier.stop 177 schedule gridRef13x419) = true := by decide +kernel

theorem entered : Lift.Entry rule 55242 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-23,37,44⟩ 176 17 55242
    (Carrier.stop 177 schedule gridRef13x419) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55242 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55242 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 85, 87, 92, 94, 97, 98, 100, 104]

theorem transferred : RawEntry witness split 55242 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55242 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55242 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55242) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55242+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55242) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55242 frame ∧
      Highway (fun i => orbit v (55242+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x419
