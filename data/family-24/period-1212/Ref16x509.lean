import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x509 150 0xf01000000100200300400000000100200000000100200000000000100000100200300400500000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 1313
#last_grid gridRef16x509 runRef16x509

namespace Ref16x509
def rule := Lift.literal 149 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 130, 132, 133, 134, 137, 138, 141, 142, 147]
def split : Second.Split 14 := ⟨2,7,14,9,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01000000100200300400000000100200000000100200000000000100000100200300400500000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 130, 132, 133, 134, 137, 138, 141, 142, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=149) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 130, 132, 133, 134, 137, 138, 141, 142, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 1313 (start 11) gridRef16x509 := runRef16x509

theorem grid : Lift.gate 150 13 11 frame split 17719
    (Carrier.stop 150 schedule gridRef16x509) = true := by decide +kernel

theorem entered : Lift.Entry rule 17719 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,24⟩ 149 11 17719
    (Carrier.stop 150 schedule gridRef16x509) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17719 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17719 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 130, 132, 133, 134, 137, 138, 141, 142, 147]

theorem transferred : RawEntry witness split 17719 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17719 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17719 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=17719) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17719+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=17719) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17719 frame ∧
      Highway (fun i => orbit v (17719+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x509
