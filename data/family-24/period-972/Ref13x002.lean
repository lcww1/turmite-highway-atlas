import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x002 176 0xc00d00e00000000100200300400000100000100200000000000100200000000100200300400500000100200000100000100000000000000100000000000100000100200300000100000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 13 "" 16384 5268
#last_grid gridRef13x002 runRef13x002

namespace Ref13x002
def rule := Lift.literal 175 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 155, 156, 159, 160, 161, 164, 166, 171, 172]
def split : Second.Split 11 := ⟨8,9,9,0,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00e00000000100200300400000100000100200000000000100200000000100200300400500000100200000100000100000000000000100000000000100000100200300000100000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 155, 156, 159, 160, 161, 164, 166, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 155, 156, 159, 160, 161, 164, 166, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 5268 (start 13) gridRef13x002 := runRef13x002

theorem grid : Lift.gate 176 16 13 frame split 46121
    (Carrier.stop 176 schedule gridRef13x002) = true := by decide +kernel

theorem entered : Lift.Entry rule 46121 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-22,34,36⟩ 175 13 46121
    (Carrier.stop 176 schedule gridRef13x002) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46121 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46121 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 155, 156, 159, 160, 161, 164, 166, 171, 172]

theorem transferred : RawEntry witness split 46121 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46121 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46121 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46121) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46121+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46121) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46121 frame ∧
      Highway (fun i => orbit v (46121+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x002
