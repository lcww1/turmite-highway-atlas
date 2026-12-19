import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x441 242 0xe00000000100000000100000000000100000100000000100200000100200000100000100200000000100200000000100200000100200000100200300000000000100200000100000000100000100000000000000100200000000100200000000000000000100200300000100200000000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 14371
#last_grid gridRef15x441 runRef15x441

namespace Ref15x441
def rule := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 219, 221, 224, 227, 228, 230, 232, 233, 234, 236, 237, 239, 240]
def split : Second.Split 13 := ⟨2,7,7,8,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000100000000100000000000100000100000000100200000100200000100000100200000000100200000000100200000100200000100200300000000000100200000100000000100000100000000000000100200000000100200000000000000000100200300000100200000000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 219, 221, 224, 227, 228, 230, 232, 233, 234, 236, 237, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 219, 221, 224, 227, 228, 230, 232, 233, 234, 236, 237, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 14371 (start 22) gridRef15x441 := runRef15x441

theorem grid : Lift.gate 242 18 22 frame split 85323
    (Carrier.stop 242 schedule gridRef15x441) = true := by decide +kernel

theorem entered : Lift.Entry rule 85323 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,39,45⟩ 241 22 85323
    (Carrier.stop 242 schedule gridRef15x441) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85323 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85323 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 168, 171, 175, 176, 177, 178, 179, 182, 183, 186, 187, 188, 189, 191, 193, 194, 196, 199, 200, 201, 205, 208, 211, 212, 215, 216, 219, 221, 224, 227, 228, 230, 232, 233, 234, 236, 237, 239, 240]

theorem transferred : RawEntry witness split 85323 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85323 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85323 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85323) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85323+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85323) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85323 frame ∧
      Highway (fun i => orbit v (85323+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x441
