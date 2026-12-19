import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1050 185 0xf01001100000100000000000000100000000000000100000000000000100200300000000000100000000000000100000000000100000000100000000100000000100200000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 2679
#last_grid gridRef16x1050 runRef16x1050

namespace Ref16x1050
def rule := Lift.literal 184 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 160, 161, 162, 166, 167, 168, 169, 171, 172, 173, 174, 176, 177, 178, 179, 181]
def split : Second.Split 14 := ⟨6,7,14,5,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xf01001100000100000000000000100000000000000100000000000000100200300000000000100000000000000100000000000100000000100000000100000000100200000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 160, 161, 162, 166, 167, 168, 169, 171, 172, 173, 174, 176, 177, 178, 179, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=184) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 160, 161, 162, 166, 167, 168, 169, 171, 172, 173, 174, 176, 177, 178, 179, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 2679 (start 11) gridRef16x1050 := runRef16x1050

theorem grid : Lift.gate 185 13 11 frame split 30127
    (Carrier.stop 185 schedule gridRef16x1050) = true := by decide +kernel

theorem entered : Lift.Entry rule 30127 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,28,29⟩ 184 11 30127
    (Carrier.stop 185 schedule gridRef16x1050) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30127 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30127 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 160, 161, 162, 166, 167, 168, 169, 171, 172, 173, 174, 176, 177, 178, 179, 181]

theorem transferred : RawEntry witness split 30127 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30127 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30127 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=30127) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30127+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=30127) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30127 frame ∧
      Highway (fun i => orbit v (30127+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1050
