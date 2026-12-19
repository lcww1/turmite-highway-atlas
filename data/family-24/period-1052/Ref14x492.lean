import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x492 182 0xd00000100000100200000100000100000100000100200000100000000100000000000000000100000100200000000000000100000000100200000000000000100200300400000100000100200000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 4330
#last_grid gridRef14x492 runRef14x492

namespace Ref14x492
def rule := Lift.literal 181 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 133, 135, 140, 141, 142, 143, 146, 147, 149, 150, 151, 152, 155, 157, 158, 159, 160, 161, 163, 164, 166, 169, 171, 173, 175, 178, 180]
def split : Second.Split 12 := ⟨6,6,1,3,4,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-19),.east⟩
def schedule := 0xd00000100000100200000100000100000100000100200000100000000100000000000000000100000100200000000000000100000000100200000000000000100200300400000100000100200000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 133, 135, 140, 141, 142, 143, 146, 147, 149, 150, 151, 152, 155, 157, 158, 159, 160, 161, 163, 164, 166, 169, 171, 173, 175, 178, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=181) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 133, 135, 140, 141, 142, 143, 146, 147, 149, 150, 151, 152, 155, 157, 158, 159, 160, 161, 163, 164, 166, 169, 171, 173, 175, 178, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 4330 (start 12) gridRef14x492 := runRef14x492

theorem grid : Lift.gate 182 15 12 frame split 36390
    (Carrier.stop 182 schedule gridRef14x492) = true := by decide +kernel

theorem entered : Lift.Entry rule 36390 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-22,34,31⟩ 181 12 36390
    (Carrier.stop 182 schedule gridRef14x492) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36390 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36390 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 133, 135, 140, 141, 142, 143, 146, 147, 149, 150, 151, 152, 155, 157, 158, 159, 160, 161, 163, 164, 166, 169, 171, 173, 175, 178, 180]

theorem transferred : RawEntry witness split 36390 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36390 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36390 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36390) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36390+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36390) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36390 frame ∧
      Highway (fun i => orbit v (36390+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x492
