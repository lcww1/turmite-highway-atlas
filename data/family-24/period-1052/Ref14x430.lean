import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x430 192 0xd00e00000000100000000000000100000100000000100200300000100000000000000000000000000100000100000000000000100200000100000000100200300000000100000100200000000100200000000000000000100000100200300400500000000000000100000000000000000100200300400500600000000000000000100200000000100200000000100000000100200300400500600000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 6399
#last_grid gridRef14x430 runRef14x430

namespace Ref14x430
def rule := Lift.literal 191 [12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 152, 153, 155, 158, 159, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171, 172, 174, 178, 179, 181, 183, 184, 185, 186, 188, 189]
def split : Second.Split 12 := ⟨6,10,11,3,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,17),.west⟩
def schedule := 0xd00e00000000100000000000000100000100000000100200300000100000000000000000000000000100000100000000000000100200000100000000100200300000000100000100200000000100200000000000000000100000100200300400500000000000000100000000000000000100200300400500600000000000000000100200000000100200000000100000000100200300400500600000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 152, 153, 155, 158, 159, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171, 172, 174, 178, 179, 181, 183, 184, 185, 186, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=191) (rs:=[12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 152, 153, 155, 158, 159, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171, 172, 174, 178, 179, 181, 183, 184, 185, 186, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 6399 (start 17) gridRef14x430 := runRef14x430

theorem grid : Lift.gate 192 16 17 frame split 51650
    (Carrier.stop 192 schedule gridRef14x430) = true := by decide +kernel

theorem entered : Lift.Entry rule 51650 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,33,38⟩ 191 17 51650
    (Carrier.stop 192 schedule gridRef14x430) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51650 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51650 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 152, 153, 155, 158, 159, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171, 172, 174, 178, 179, 181, 183, 184, 185, 186, 188, 189]

theorem transferred : RawEntry witness split 51650 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51650 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51650 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=51650) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51650+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=51650) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51650 frame ∧
      Highway (fun i => orbit v (51650+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x430
