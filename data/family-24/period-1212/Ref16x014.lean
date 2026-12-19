import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x014 169 0xf01000000100000100200300400000000000100200300000100000000100200300000000000000000100000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 3800
#last_grid gridRef16x014 runRef16x014

namespace Ref16x014
def rule := Lift.literal 168 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 150, 151, 153, 157, 158, 159, 164, 166]
def split : Second.Split 14 := ⟨0,0,14,11,12,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01000000100000100200300400000000000100200300000100000000100200300000000000000000100000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 150, 151, 153, 157, 158, 159, 164, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=168) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 150, 151, 153, 157, 158, 159, 164, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 3800 (start 22) gridRef16x014 := runRef16x014

theorem grid : Lift.gate 169 21 22 frame split 34813
    (Carrier.stop 169 schedule gridRef16x014) = true := by decide +kernel

theorem entered : Lift.Entry rule 34813 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,33,28⟩ 168 22 34813
    (Carrier.stop 169 schedule gridRef16x014) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34813 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34813 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 150, 151, 153, 157, 158, 159, 164, 166]

theorem transferred : RawEntry witness split 34813 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34813 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34813 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34813) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34813+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34813) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34813 frame ∧
      Highway (fun i => orbit v (34813+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x014
