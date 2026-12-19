import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x195 189 0xf01000000100000000100000100200300000100200300400000000000100200000000000100000000000000100200300000000100200000100200000100200000100200300000000100000100200000100200300400500600000100000000100200300400000000100000100000100200300400000000100000000100000000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 8941
#last_grid gridRef16x195 runRef16x195

namespace Ref16x195
def rule := Lift.literal 188 [14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 149, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 170, 171, 172, 177, 181, 183, 184, 186]
def split : Second.Split 14 := ⟨10,12,14,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-13),.south⟩
def schedule := 0xf01000000100000000100000100200300000100200300400000000000100200000000000100000000000000100200300000000100200000100200000100200000100200300000000100000100200000100200300400500600000100000000100200300400000000100000100000100200300400000000100000000100000000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 149, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 170, 171, 172, 177, 181, 183, 184, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=188) (rs:=[14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 149, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 170, 171, 172, 177, 181, 183, 184, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 8941 (start 24) gridRef16x195 := runRef16x195

theorem grid : Lift.gate 189 16 24 frame split 79591
    (Carrier.stop 189 schedule gridRef16x195) = true := by decide +kernel

theorem entered : Lift.Entry rule 79591 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-17,37,42⟩ 188 24 79591
    (Carrier.stop 189 schedule gridRef16x195) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79591 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79591 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 149, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 170, 171, 172, 177, 181, 183, 184, 186]

theorem transferred : RawEntry witness split 79591 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79591 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79591 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79591) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79591+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79591) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79591 frame ∧
      Highway (fun i => orbit v (79591+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x195
