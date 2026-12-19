import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x178 206 0xf01001100000100000000000000100200300000100000000000000000100200000000000100000000100200000000000100000100200000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 6347
#last_grid gridRef16x178 runRef16x178

namespace Ref16x178
def rule := Lift.literal 205 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 172, 174, 175, 176, 179, 180, 182, 183, 184, 187, 188, 189, 190, 191, 193, 197, 198, 199, 200, 202]
def split : Second.Split 14 := ⟨11,1,1,0,11,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xf01001100000100000000000000100200300000100000000000000000100200000000000100000000100200000000000100000100200000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 172, 174, 175, 176, 179, 180, 182, 183, 184, 187, 188, 189, 190, 191, 193, 197, 198, 199, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=205) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 172, 174, 175, 176, 179, 180, 182, 183, 184, 187, 188, 189, 190, 191, 193, 197, 198, 199, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 6347 (start 23) gridRef16x178 := runRef16x178

theorem grid : Lift.gate 206 13 23 frame split 65483
    (Carrier.stop 206 schedule gridRef16x178) = true := by decide +kernel

theorem entered : Lift.Entry rule 65483 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,36,40⟩ 205 23 65483
    (Carrier.stop 206 schedule gridRef16x178) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65483 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65483 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 172, 174, 175, 176, 179, 180, 182, 183, 184, 187, 188, 189, 190, 191, 193, 197, 198, 199, 200, 202]

theorem transferred : RawEntry witness split 65483 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65483 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65483 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=65483) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65483+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=65483) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65483 frame ∧
      Highway (fun i => orbit v (65483+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x178
