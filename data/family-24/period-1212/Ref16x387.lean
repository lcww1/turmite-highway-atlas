import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x387 224 0xf00000100200300400500600700000000000000100000100000100200300000000100200000000100200000000100200000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 39 "" 16384 17591
#last_grid gridRef16x387 runRef16x387

namespace Ref16x387
def rule := Lift.literal 223 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 198, 199, 202, 203, 207, 209, 211, 212, 213, 214, 222]
def split : Second.Split 14 := ⟨10,0,2,1,12,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,19),.west⟩
def schedule := 0xf00000100200300400500600700000000000000100000100000100200300000000100200000000100200000000100200000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 198, 199, 202, 203, 207, 209, 211, 212, 213, 214, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 198, 199, 202, 203, 207, 209, 211, 212, 213, 214, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 17591 (start 39) gridRef16x387 := runRef16x387

theorem grid : Lift.gate 224 17 39 frame split 133570
    (Carrier.stop 224 schedule gridRef16x387) = true := by decide +kernel

theorem entered : Lift.Entry rule 133570 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-35,-14,59,39⟩ 223 39 133570
    (Carrier.stop 224 schedule gridRef16x387) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 133570 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 133570 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 198, 199, 202, 203, 207, 209, 211, 212, 213, 214, 222]

theorem transferred : RawEntry witness split 133570 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 133570 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 133570 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=133570) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (133570+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=133570) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 133570 frame ∧
      Highway (fun i => orbit v (133570+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x387
