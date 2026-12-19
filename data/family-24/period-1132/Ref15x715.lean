import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x715 223 0xe00f00000100200300400500600700800900a00b00c00d00e00f01000000100000100000000100200000000000100200300400500600700800900a00000000100000000100200300000100200000100200000100200000100200000100000100000100200300000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 9524
#last_grid gridRef15x715 runRef15x715

namespace Ref15x715
def rule := Lift.literal 222 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 162, 165, 168, 171, 174, 178, 179, 181, 182, 193, 194, 195, 198, 199, 201, 203, 220]
def split : Second.Split 13 := ⟨4,3,1,6,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-18),.south⟩
def schedule := 0xe00f00000100200300400500600700800900a00b00c00d00e00f01000000100000100000000100200000000000100200300400500600700800900a00000000100000000100200300000100200000100200000100200000100200000100000100000100200300000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 162, 165, 168, 171, 174, 178, 179, 181, 182, 193, 194, 195, 198, 199, 201, 203, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 162, 165, 168, 171, 174, 178, 179, 181, 182, 193, 194, 195, 198, 199, 201, 203, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 9524 (start 15) gridRef15x715 := runRef15x715

theorem grid : Lift.gate 223 13 15 frame split 74469
    (Carrier.stop 223 schedule gridRef15x715) = true := by decide +kernel

theorem entered : Lift.Entry rule 74469 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-19,50,40⟩ 222 15 74469
    (Carrier.stop 223 schedule gridRef15x715) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74469 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74469 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 158, 160, 162, 165, 168, 171, 174, 178, 179, 181, 182, 193, 194, 195, 198, 199, 201, 203]

theorem transferred : RawEntry witness split 74469 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74469 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74469 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74469) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74469+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74469) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74469 frame ∧
      Highway (fun i => orbit v (74469+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x715
