import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x757 206 0xe00000000100000100200300400000100000100000000000100200300000100200300000100200000000000100200000100200300400000100000000000000100200000000100200000100000100200000100200300000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7644
#last_grid gridRef15x757 runRef15x757

namespace Ref15x757
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 160, 161, 164, 165, 166, 167, 169, 174, 177, 178, 179, 182, 186, 190, 191, 192, 194, 196, 201, 203, 204]
def split : Second.Split 13 := ⟨6,5,12,4,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-1),.east⟩
def schedule := 0xe00000000100000100200300400000100000100000000000100200300000100200300000100200000000000100200000100200300400000100000000000000100200000000100200000100000100200000100200300000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 160, 161, 164, 165, 166, 167, 169, 174, 177, 178, 179, 182, 186, 190, 191, 192, 194, 196, 201, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 160, 161, 164, 165, 166, 167, 169, 174, 177, 178, 179, 182, 186, 190, 191, 192, 194, 196, 201, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 7644 (start 17) gridRef15x757 := runRef15x757

theorem grid : Lift.gate 206 34 17 frame split 68414
    (Carrier.stop 206 schedule gridRef15x757) = true := by decide +kernel

theorem entered : Lift.Entry rule 68414 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-23,38,44⟩ 205 17 68414
    (Carrier.stop 206 schedule gridRef15x757) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68414 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68414 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 160, 161, 164, 165, 166, 167, 169, 174, 177, 178, 179, 182, 186, 190, 191, 192, 194, 196, 201, 203, 204]

theorem transferred : RawEntry witness split 68414 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68414 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68414 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=68414) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68414+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=68414) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68414 frame ∧
      Highway (fun i => orbit v (68414+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x757
