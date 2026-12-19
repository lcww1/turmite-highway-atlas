import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1095 184 0xf01001100000100000100000000000000000000000100200300400000000000000100000000000100000100200300000000100000100000100000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 5076
#last_grid gridRef16x1095 runRef16x1095

namespace Ref16x1095
def rule := Lift.literal 183 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 147, 149, 151, 152, 156, 158, 159, 160, 162, 163, 164, 165, 170, 171, 172, 173, 174, 175, 176, 178, 180]
def split : Second.Split 14 := ⟨6,4,14,5,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01001100000100000100000000000000000000000100200300400000000000000100000000000100000100200300000000100000100000100000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 147, 149, 151, 152, 156, 158, 159, 160, 162, 163, 164, 165, 170, 171, 172, 173, 174, 175, 176, 178, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=183) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 147, 149, 151, 152, 156, 158, 159, 160, 162, 163, 164, 165, 170, 171, 172, 173, 174, 175, 176, 178, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 5076 (start 26) gridRef16x1095 := runRef16x1095

theorem grid : Lift.gate 184 20 26 frame split 45449
    (Carrier.stop 184 schedule gridRef16x1095) = true := by decide +kernel

theorem entered : Lift.Entry rule 45449 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-14,41,33⟩ 183 26 45449
    (Carrier.stop 184 schedule gridRef16x1095) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45449 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45449 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 147, 149, 151, 152, 156, 158, 159, 160, 162, 163, 164, 165, 170, 171, 172, 173, 174, 175, 176, 178, 180]

theorem transferred : RawEntry witness split 45449 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45449 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45449 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45449) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45449+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45449) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45449 frame ∧
      Highway (fun i => orbit v (45449+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1095
