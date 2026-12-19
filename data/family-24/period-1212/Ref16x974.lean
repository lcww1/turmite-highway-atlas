import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x974 164 0xf01001100000000000000100000100000100200000000000000000100000100000000100200000000100000000000000100200000000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 3610
#last_grid gridRef16x974 runRef16x974

namespace Ref16x974
def rule := Lift.literal 163 [14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 147, 148, 149, 150, 153, 155, 157, 158, 159, 160]
def split : Second.Split 14 := ⟨4,12,14,7,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,8),.west⟩
def schedule := 0xf01001100000000000000100000100000100200000000000000000100000100000000100200000000100000000000000100200000000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 147, 148, 149, 150, 153, 155, 157, 158, 159, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=163) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 147, 148, 149, 150, 153, 155, 157, 158, 159, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 3610 (start 25) gridRef16x974 := runRef16x974

theorem grid : Lift.gate 164 18 25 frame split 38704
    (Carrier.stop 164 schedule gridRef16x974) = true := by decide +kernel

theorem entered : Lift.Entry rule 38704 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,35,30⟩ 163 25 38704
    (Carrier.stop 164 schedule gridRef16x974) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38704 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38704 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 147, 148, 149, 150, 153, 155, 157, 158, 159, 160]

theorem transferred : RawEntry witness split 38704 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38704 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38704 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38704) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38704+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38704) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38704 frame ∧
      Highway (fun i => orbit v (38704+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x974
