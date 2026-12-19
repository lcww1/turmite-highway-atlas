import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x051 208 0xc00d00e00000000100200000000000100200300000000100000000000000000100000100000100000000000000100000100200000000100000100200000000100200000100000000000100000000000100200000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 7912
#last_grid gridRef13x051 runRef13x051

namespace Ref13x051
def rule := Lift.literal 207 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 155, 156, 157, 159, 160, 161, 163, 166, 167, 170, 172, 173, 176, 178, 179, 180, 181, 183, 185, 187, 188, 189, 190, 191, 193, 194, 198, 199, 200, 203, 204]
def split : Second.Split 11 := ⟨0,4,3,8,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-13),.east⟩
def schedule := 0xc00d00e00000000100200000000000100200300000000100000000000000000100000100000100000000000000100000100200000000100000100200000000100200000100000000000100000000000100200000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 155, 156, 157, 159, 160, 161, 163, 166, 167, 170, 172, 173, 176, 178, 179, 180, 181, 183, 185, 187, 188, 189, 190, 191, 193, 194, 198, 199, 200, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 155, 156, 157, 159, 160, 161, 163, 166, 167, 170, 172, 173, 176, 178, 179, 180, 181, 183, 185, 187, 188, 189, 190, 191, 193, 194, 198, 199, 200, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 7912 (start 24) gridRef13x051 := runRef13x051

theorem grid : Lift.gate 208 15 24 frame split 70870
    (Carrier.stop 208 schedule gridRef13x051) = true := by decide +kernel

theorem entered : Lift.Entry rule 70870 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-16,40,43⟩ 207 24 70870
    (Carrier.stop 208 schedule gridRef13x051) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70870 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70870 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 155, 156, 157, 159, 160, 161, 163, 166, 167, 170, 172, 173, 176, 178, 179, 180, 181, 183, 185, 187, 188, 189, 190, 191, 193, 194, 198, 199, 200, 203, 204]

theorem transferred : RawEntry witness split 70870 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70870 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70870 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=70870) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70870+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=70870) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70870 frame ∧
      Highway (fun i => orbit v (70870+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x051
