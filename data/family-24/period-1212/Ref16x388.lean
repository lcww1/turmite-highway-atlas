import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x388 223 0xf01001100000000100200000000000100000000000000100000100200300400500000100200000100200300000000100200000000100000100000100000100000000100000000100200300400000100000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 27 "" 16384 8871
#last_grid gridRef16x388 runRef16x388

namespace Ref16x388
def rule := Lift.literal 222 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 200, 206, 208, 209, 210, 211, 213, 214, 215, 218, 219]
def split : Second.Split 14 := ⟨10,0,1,1,12,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xf01001100000000100200000000000100000000000000100000100200300400500000100200000100200300000000100200000000100000100000100000100000000100000000100200300400000100000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 200, 206, 208, 209, 210, 211, 213, 214, 215, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=222) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 200, 206, 208, 209, 210, 211, 213, 214, 215, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 8871 (start 27) gridRef16x388 := runRef16x388

theorem grid : Lift.gate 223 13 27 frame split 80747
    (Carrier.stop 223 schedule gridRef16x388) = true := by decide +kernel

theorem entered : Lift.Entry rule 80747 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-18,41,40⟩ 222 27 80747
    (Carrier.stop 223 schedule gridRef16x388) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80747 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80747 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 200, 206, 208, 209, 210, 211, 213, 214, 215, 218, 219]

theorem transferred : RawEntry witness split 80747 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80747 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80747 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=80747) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80747+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=80747) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80747 frame ∧
      Highway (fun i => orbit v (80747+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x388
