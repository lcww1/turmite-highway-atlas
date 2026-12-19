import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x406 185 0xc00000000100200000100000000000100000000000000000100000000100200000100000000100000000100200000000000000000000000100200000100000100200300000000100200000000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 13 "" 16384 4565
#last_grid gridRef13x406 runRef13x406

namespace Ref13x406
def rule := Lift.literal 184 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 128, 131, 132, 133, 134, 135, 138, 139, 143, 145, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 161, 163, 166, 167, 169, 170, 171, 172, 173, 175, 176, 177, 179, 182, 183]
def split : Second.Split 11 := ⟨3,3,10,5,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xc00000000100200000100000000000100000000000000000100000000100200000100000000100000000100200000000000000000000000100200000100000100200300000000100200000000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 128, 131, 132, 133, 134, 135, 138, 139, 143, 145, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 161, 163, 166, 167, 169, 170, 171, 172, 173, 175, 176, 177, 179, 182, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=184) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 128, 131, 132, 133, 134, 135, 138, 139, 143, 145, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 161, 163, 166, 167, 169, 170, 171, 172, 173, 175, 176, 177, 179, 182, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 4565 (start 13) gridRef13x406 := runRef13x406

theorem grid : Lift.gate 185 17 13 frame split 41448
    (Carrier.stop 185 schedule gridRef13x406) = true := by decide +kernel

theorem entered : Lift.Entry rule 41448 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,35,31⟩ 184 13 41448
    (Carrier.stop 185 schedule gridRef13x406) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41448 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41448 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 128, 131, 132, 133, 134, 135, 138, 139, 143, 145, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 161, 163, 166, 167, 169, 170, 171, 172, 173, 175, 176, 177, 179, 182, 183]

theorem transferred : RawEntry witness split 41448 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41448 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41448 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=41448) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41448+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=41448) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41448 frame ∧
      Highway (fun i => orbit v (41448+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x406
