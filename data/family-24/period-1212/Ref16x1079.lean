import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1079 190 0xf01001100000100000100000000100000000000000000100200000100000000000000000000100200300400000000100200000000000100000100000100000100200000100200300000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 5482
#last_grid gridRef16x1079 runRef16x1079

namespace Ref16x1079
def rule := Lift.literal 189 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 145, 148, 150, 152, 154, 155, 156, 159, 160, 165, 166, 167, 168, 169, 170, 172, 175, 176, 177, 178, 179, 181, 182, 184, 186]
def split : Second.Split 14 := ⟨5,6,14,6,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01001100000100000100000000100000000000000000100200000100000000000000000000100200300400000000100200000000000100000100000100000100200000100200300000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 145, 148, 150, 152, 154, 155, 156, 159, 160, 165, 166, 167, 168, 169, 170, 172, 175, 176, 177, 178, 179, 181, 182, 184, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=189) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 145, 148, 150, 152, 154, 155, 156, 159, 160, 165, 166, 167, 168, 169, 170, 172, 175, 176, 177, 178, 179, 181, 182, 184, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 5482 (start 30) gridRef16x1079 := runRef16x1079

theorem grid : Lift.gate 190 20 30 frame split 52457
    (Carrier.stop 190 schedule gridRef16x1079) = true := by decide +kernel

theorem entered : Lift.Entry rule 52457 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-14,43,38⟩ 189 30 52457
    (Carrier.stop 190 schedule gridRef16x1079) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52457 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52457 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 145, 148, 150, 152, 154, 155, 156, 159, 160, 165, 166, 167, 168, 169, 170, 172, 175, 176, 177, 178, 179, 181, 182, 184, 186]

theorem transferred : RawEntry witness split 52457 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52457 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52457 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=52457) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52457+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=52457) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52457 frame ∧
      Highway (fun i => orbit v (52457+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1079
