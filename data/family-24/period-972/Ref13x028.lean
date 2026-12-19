import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x028 176 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000000100200300000100000000100200300000000000100200300400000000100000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 7573
#last_grid gridRef13x028 runRef13x028

namespace Ref13x028
def rule := Lift.literal 175 [11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 86, 87, 88, 92, 93, 95, 99, 100, 101, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨8,7,7,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(30,-28),.east⟩
def schedule := 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000000100200300000100000000100200300000000000100200300400000000100000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 86, 87, 88, 92, 93, 95, 99, 100, 101, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 86, 87, 88, 92, 93, 95, 99, 100, 101, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 7573 (start 17) gridRef13x028 := runRef13x028

theorem grid : Lift.gate 176 15 17 frame split 71440
    (Carrier.stop 176 schedule gridRef13x028) = true := by decide +kernel

theorem entered : Lift.Entry rule 71440 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-31,45,41⟩ 175 17 71440
    (Carrier.stop 176 schedule gridRef13x028) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71440 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71440 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 86, 87, 88, 92, 93, 95, 99, 100, 101]

theorem transferred : RawEntry witness split 71440 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71440 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71440 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71440) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71440+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71440) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71440 frame ∧
      Highway (fun i => orbit v (71440+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x028
