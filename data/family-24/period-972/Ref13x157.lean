import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x157 171 0xc00000000000000100000000000100000000000000000100200000000100000000000000000000100200300000000100000100000000000000000000000100200000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 5474
#last_grid gridRef13x157 runRef13x157

namespace Ref13x157
def rule := Lift.literal 170 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 130, 131, 132, 133, 134, 135, 136, 138, 140, 141, 145, 146, 147, 148, 149, 150, 152, 153, 156, 157, 158, 159, 160, 162, 163, 164, 166, 167, 168, 169]
def split : Second.Split 11 := ⟨1,3,1,7,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00000000000000100000000000100000000000000000100200000000100000000000000000000100200300000000100000100000000000000000000000100200000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 130, 131, 132, 133, 134, 135, 136, 138, 140, 141, 145, 146, 147, 148, 149, 150, 152, 153, 156, 157, 158, 159, 160, 162, 163, 164, 166, 167, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=170) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 130, 131, 132, 133, 134, 135, 136, 138, 140, 141, 145, 146, 147, 148, 149, 150, 152, 153, 156, 157, 158, 159, 160, 162, 163, 164, 166, 167, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 5474 (start 19) gridRef13x157 := runRef13x157

theorem grid : Lift.gate 171 18 19 frame split 54210
    (Carrier.stop 171 schedule gridRef13x157) = true := by decide +kernel

theorem entered : Lift.Entry rule 54210 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-15,48,38⟩ 170 19 54210
    (Carrier.stop 171 schedule gridRef13x157) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54210 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54210 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 130, 131, 132, 133, 134, 135, 136, 138, 140, 141, 145, 146, 147, 148, 149, 150, 152, 153, 156, 157, 158, 159, 160, 162, 163, 164, 166, 167, 168, 169]

theorem transferred : RawEntry witness split 54210 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54210 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54210 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54210) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54210+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54210) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54210 frame ∧
      Highway (fun i => orbit v (54210+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x157
