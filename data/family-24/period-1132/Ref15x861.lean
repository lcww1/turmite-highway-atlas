import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x861 244 0xe00000100000000100000100200000100200300000100200300400000100200000100200300400000100200000100000000100200000100200000100200300000000000100200000100000000100000100000000000000100200000000100200000000000000000100200300000100200000000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 10635
#last_grid gridRef15x861 runRef15x861

namespace Ref15x861
def rule := Lift.literal 243 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 214, 217, 222, 225, 230, 234, 237, 239, 240, 242]
def split : Second.Split 13 := ⟨5,1,7,5,10,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100000000100000100200000100200300000100200300400000100200000100200300400000100200000100000000100200000100200000100200300000000000100200000100000000100000100000000000000100200000000100200000000000000000100200300000100200000000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 214, 217, 222, 225, 230, 234, 237, 239, 240, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=243) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 214, 217, 222, 225, 230, 234, 237, 239, 240, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 10635 (start 22) gridRef15x861 := runRef15x861

theorem grid : Lift.gate 244 13 22 frame split 67471
    (Carrier.stop 244 schedule gridRef15x861) = true := by decide +kernel

theorem entered : Lift.Entry rule 67471 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-14,37,34⟩ 243 22 67471
    (Carrier.stop 244 schedule gridRef15x861) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67471 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67471 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 214, 217, 222, 225, 230, 234, 237, 239, 240, 242]

theorem transferred : RawEntry witness split 67471 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67471 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67471 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67471) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67471+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67471) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67471 frame ∧
      Highway (fun i => orbit v (67471+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x861
