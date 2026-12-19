import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x076 188 0xf01001101201301400000000100000100200000100200300000100000100200300000100200300400000000100200000000100200000100200300400500000100200300400500000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 2944
#last_grid gridRef16x076 runRef16x076

namespace Ref16x076
def rule := Lift.literal 187 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 146, 152, 155, 156, 159, 160, 165, 169, 171, 175, 178, 180, 181]
def split : Second.Split 14 := ⟨0,5,1,11,7,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf01001101201301400000000100000100200000100200300000100000100200300000100200300400000000100200000000100200000100200300400500000100200300400500000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 146, 152, 155, 156, 159, 160, 165, 169, 171, 175, 178, 180, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=187) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 146, 152, 155, 156, 159, 160, 165, 169, 171, 175, 178, 180, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 2944 (start 11) gridRef16x076 := runRef16x076

theorem grid : Lift.gate 188 13 11 frame split 32097
    (Carrier.stop 188 schedule gridRef16x076) = true := by decide +kernel

theorem entered : Lift.Entry rule 32097 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,28,35⟩ 187 11 32097
    (Carrier.stop 188 schedule gridRef16x076) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32097 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32097 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 146, 152, 155, 156, 159, 160, 165, 169, 171, 175, 178, 180, 181]

theorem transferred : RawEntry witness split 32097 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32097 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32097 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32097) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32097+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32097) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32097 frame ∧
      Highway (fun i => orbit v (32097+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x076
