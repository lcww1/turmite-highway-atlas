import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x250 169 0xc00d00000100200000100000000100200300400500000000100000000100000100000100000100000000000000000100200000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1579
#last_grid gridRef13x250 runRef13x250

namespace Ref13x250
def rule := Lift.literal 168 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 134, 135, 138, 139, 140, 141, 142, 144, 146, 148, 150, 151, 153, 154, 160, 161, 163, 166]
def split : Second.Split 11 := ⟨2,0,10,6,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00d00000100200000100000000100200300400500000000100000000100000100000100000100000000000000000100200000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 134, 135, 138, 139, 140, 141, 142, 144, 146, 148, 150, 151, 153, 154, 160, 161, 163, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=168) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 134, 135, 138, 139, 140, 141, 142, 144, 146, 148, 150, 151, 153, 154, 160, 161, 163, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 1579 (start 11) gridRef13x250 := runRef13x250

theorem grid : Lift.gate 169 21 11 frame split 18840
    (Carrier.stop 169 schedule gridRef13x250) = true := by decide +kernel

theorem entered : Lift.Entry rule 18840 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,27,29⟩ 168 11 18840
    (Carrier.stop 169 schedule gridRef13x250) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18840 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18840 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 134, 135, 138, 139, 140, 141, 142, 144, 146, 148, 150, 151, 153, 154, 160, 161, 163, 166]

theorem transferred : RawEntry witness split 18840 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18840 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18840 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18840) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18840+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18840) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18840 frame ∧
      Highway (fun i => orbit v (18840+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x250
