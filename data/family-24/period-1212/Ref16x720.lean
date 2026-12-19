import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x720 172 0xf00000000100000100200300400000100200000000000000100200300000100200300400500600000000000100200000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 4142
#last_grid gridRef16x720 runRef16x720

namespace Ref16x720
def rule := Lift.literal 171 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 144, 145, 152, 156, 157, 158, 159, 162, 167, 169, 170]
def split : Second.Split 14 := ⟨8,3,14,3,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf00000000100000100200300400000100200000000000000100200300000100200300400500600000000000100200000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 144, 145, 152, 156, 157, 158, 159, 162, 167, 169, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=171) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 144, 145, 152, 156, 157, 158, 159, 162, 167, 169, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 4142 (start 23) gridRef16x720 := runRef16x720

theorem grid : Lift.gate 172 18 23 frame split 38277
    (Carrier.stop 172 schedule gridRef16x720) = true := by decide +kernel

theorem entered : Lift.Entry rule 38277 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-12,35,30⟩ 171 23 38277
    (Carrier.stop 172 schedule gridRef16x720) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38277 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38277 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 144, 145, 152, 156, 157, 158, 159, 162, 167, 169, 170]

theorem transferred : RawEntry witness split 38277 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38277 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38277 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38277) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38277+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38277) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38277 frame ∧
      Highway (fun i => orbit v (38277+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x720
