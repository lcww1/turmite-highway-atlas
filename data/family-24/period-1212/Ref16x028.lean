import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x028 201 0xf01000000000100000100200000000000100200000000000100000000000100000100200000100200300000000100000000100200000000000000000000100200300400500000000000100000000000000000000000000100200300400500600000000000000000100200300000000000100200000000100200000000000000000000000100200300400500600700800900000000100000000100200000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 9462
#last_grid gridRef16x028 runRef16x028

namespace Ref16x028
def rule := Lift.literal 200 [14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 102, 103, 113, 114, 115, 116, 117, 118, 119, 122, 123, 126, 127, 128, 132, 133, 134, 135, 136, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 160, 161, 162, 163, 164, 165, 168, 169, 171, 172, 176, 179, 181, 182, 183, 185, 186, 187, 190, 191, 192, 195, 197, 198]
def split : Second.Split 14 := ⟨0,1,13,11,11,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-2),.south⟩
def schedule := 0xf01000000000100000100200000000000100200000000000100000000000100000100200000100200300000000100000000100200000000000000000000100200300400500000000000100000000000000000000000000100200300400500600000000000000000100200300000000000100200000000100200000000000000000000000100200300400500600700800900000000100000000100200000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 102, 103, 113, 114, 115, 116, 117, 118, 119, 122, 123, 126, 127, 128, 132, 133, 134, 135, 136, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 160, 161, 162, 163, 164, 165, 168, 169, 171, 172, 176, 179, 181, 182, 183, 185, 186, 187, 190, 191, 192, 195, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=200) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 102, 103, 113, 114, 115, 116, 117, 118, 119, 122, 123, 126, 127, 128, 132, 133, 134, 135, 136, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 160, 161, 162, 163, 164, 165, 168, 169, 171, 172, 176, 179, 181, 182, 183, 185, 186, 187, 190, 191, 192, 195, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 9462 (start 28) gridRef16x028 := runRef16x028

theorem grid : Lift.gate 201 37 28 frame split 82173
    (Carrier.stop 201 schedule gridRef16x028) = true := by decide +kernel

theorem entered : Lift.Entry rule 82173 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-27,53,42⟩ 200 28 82173
    (Carrier.stop 201 schedule gridRef16x028) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82173 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82173 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 102, 103, 113, 114, 115, 116, 117, 118, 119, 122, 123, 126, 127, 128, 132, 133, 134, 135, 136, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 160, 161, 162, 163, 164, 165, 168, 169, 171, 172, 176, 179, 181, 182, 183, 185, 186, 187, 190, 191, 192, 195, 197, 198]

theorem transferred : RawEntry witness split 82173 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82173 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82173 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=82173) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82173+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=82173) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82173 frame ∧
      Highway (fun i => orbit v (82173+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x028
