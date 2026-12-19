import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x376 212 0xf00000000100000100000000000100200000100200300000100200000000000000000100200000000100200300400000000000100200000100000000100200300400500000000000000000100200000100000100200000000000000100200300400500000100200000100000100000100000100200000000000000100200000000100000000100200000000000000000100000100000100200300400000100000000000100200000000100200000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 8341
#last_grid gridRef16x376 runRef16x376

namespace Ref16x376
def rule := Lift.literal 211 [14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 103, 104, 105, 107, 112, 114, 116, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 132, 133, 136, 138, 140, 142, 145, 151, 152, 153, 154, 157, 159, 162, 163, 164, 165, 166, 172, 173, 175, 178, 179, 180, 185, 186, 189, 190, 191, 192, 193, 196, 200, 203, 204, 205, 207, 209, 210]
def split : Second.Split 14 := ⟨10,0,13,1,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-21),.south⟩
def schedule := 0xf00000000100000100000000000100200000100200300000100200000000000000000100200000000100200300400000000000100200000100000000100200300400500000000000000000100200000100000100200000000000000100200300400500000100200000100000100000100000100200000000000000100200000000100000000100200000000000000000100000100000100200300400000100000000000100200000000100200000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 103, 104, 105, 107, 112, 114, 116, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 132, 133, 136, 138, 140, 142, 145, 151, 152, 153, 154, 157, 159, 162, 163, 164, 165, 166, 172, 173, 175, 178, 179, 180, 185, 186, 189, 190, 191, 192, 193, 196, 200, 203, 204, 205, 207, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=211) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 103, 104, 105, 107, 112, 114, 116, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 132, 133, 136, 138, 140, 142, 145, 151, 152, 153, 154, 157, 159, 162, 163, 164, 165, 166, 172, 173, 175, 178, 179, 180, 185, 186, 189, 190, 191, 192, 193, 196, 200, 203, 204, 205, 207, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 8341 (start 20) gridRef16x376 := runRef16x376

theorem grid : Lift.gate 212 13 20 frame split 62935
    (Carrier.stop 212 schedule gridRef16x376) = true := by decide +kernel

theorem entered : Lift.Entry rule 62935 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-22,35,38⟩ 211 20 62935
    (Carrier.stop 212 schedule gridRef16x376) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62935 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62935 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 95, 96, 99, 100, 103, 104, 105, 107, 112, 114, 116, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 132, 133, 136, 138, 140, 142, 145, 151, 152, 153, 154, 157, 159, 162, 163, 164, 165, 166, 172, 173, 175, 178, 179, 180, 185, 186, 189, 190, 191, 192, 193, 196, 200, 203, 204, 205, 207, 209, 210]

theorem transferred : RawEntry witness split 62935 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62935 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62935 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62935) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62935+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62935) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62935 frame ∧
      Highway (fun i => orbit v (62935+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x376
