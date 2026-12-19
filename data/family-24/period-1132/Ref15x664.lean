import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x664 206 0xe00f01001101200000100000000100200300000000100200300000000100200300400000100000100200000100200300400500000100000000100200300400500600000100000000100000100200300000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 25 "" 16384 9263
#last_grid gridRef15x664 runRef15x664

namespace Ref15x664
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 168, 169, 171, 177, 180, 182, 187, 188, 192, 193, 197, 198, 200]
def split : Second.Split 13 := ⟨3,11,6,7,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f01001101200000100000000100200300000000100200300000000100200300400000100000100200000100200300400500000100000000100200300400500600000100000000100000100200300000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 168, 169, 171, 177, 180, 182, 187, 188, 192, 193, 197, 198, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 168, 169, 171, 177, 180, 182, 187, 188, 192, 193, 197, 198, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 9263 (start 25) gridRef15x664 := runRef15x664

theorem grid : Lift.gate 206 17 25 frame split 67987
    (Carrier.stop 206 schedule gridRef15x664) = true := by decide +kernel

theorem entered : Lift.Entry rule 67987 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-18,38,40⟩ 205 25 67987
    (Carrier.stop 206 schedule gridRef15x664) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67987 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67987 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 168, 169, 171, 177, 180, 182, 187, 188, 192, 193, 197, 198, 200]

theorem transferred : RawEntry witness split 67987 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67987 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67987 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67987) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67987+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67987) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67987 frame ∧
      Highway (fun i => orbit v (67987+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x664
