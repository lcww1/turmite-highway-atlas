import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x046 166 0xc00000000000100000100200000000100200300400000100200000000100200300000000100200300000100200000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 3649
#last_grid gridRef13x046 runRef13x046

namespace Ref13x046
def rule := Lift.literal 165 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 127, 128, 129, 130, 131, 134, 135, 138, 142, 143, 147, 148, 151, 156, 157, 160, 162, 163, 164]
def split : Second.Split 11 := ⟨0,3,10,8,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xc00000000000100000100200000000100200300400000100200000000100200300000000100200300000100200000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 127, 128, 129, 130, 131, 134, 135, 138, 142, 143, 147, 148, 151, 156, 157, 160, 162, 163, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=165) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 127, 128, 129, 130, 131, 134, 135, 138, 142, 143, 147, 148, 151, 156, 157, 160, 162, 163, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 3649 (start 19) gridRef13x046 := runRef13x046

theorem grid : Lift.gate 166 17 19 frame split 36980
    (Carrier.stop 166 schedule gridRef13x046) = true := by decide +kernel

theorem entered : Lift.Entry rule 36980 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-15,39,34⟩ 165 19 36980
    (Carrier.stop 166 schedule gridRef13x046) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36980 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36980 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 127, 128, 129, 130, 131, 134, 135, 138, 142, 143, 147, 148, 151, 156, 157, 160, 162, 163, 164]

theorem transferred : RawEntry witness split 36980 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36980 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36980 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36980) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36980+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36980) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36980 frame ∧
      Highway (fun i => orbit v (36980+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x046
