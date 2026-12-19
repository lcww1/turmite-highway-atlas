import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x298 152 0xc00d00e00000100200300400000000100200000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000100000000100200300000000000100200300400500000000100200000000000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1682
#last_grid gridRef13x298 runRef13x298

namespace Ref13x298
def rule := Lift.literal 151 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 81, 82, 85, 86, 92, 93, 94, 98, 99, 101, 103, 104, 105, 117, 130, 139, 142, 143, 148]
def split : Second.Split 11 := ⟨6,5,1,2,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xc00d00e00000100200300400000000100200000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000100000000100200300000000000100200300400500000000100200000000000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 81, 82, 85, 86, 92, 93, 94, 98, 99, 101, 103, 104, 105, 117, 130, 139, 142, 143, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=151) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 81, 82, 85, 86, 92, 93, 94, 98, 99, 101, 103, 104, 105, 117, 130, 139, 142, 143, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 1682 (start 11) gridRef13x298 := runRef13x298

theorem grid : Lift.gate 152 18 11 frame split 19462
    (Carrier.stop 152 schedule gridRef13x298) = true := by decide +kernel

theorem entered : Lift.Entry rule 19462 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,28,27⟩ 151 11 19462
    (Carrier.stop 152 schedule gridRef13x298) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19462 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19462 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 81, 82, 85, 86, 92, 93, 94, 98, 99, 101, 103, 104, 105, 117, 130, 139, 142, 143, 148]

theorem transferred : RawEntry witness split 19462 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19462 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19462 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=19462) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19462+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=19462) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19462 frame ∧
      Highway (fun i => orbit v (19462+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x298
