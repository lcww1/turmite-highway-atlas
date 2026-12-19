import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x423 233 0xe00000100000000000100200000000000000000000000000100000100200000100200300400000100000000100200000100200000100200000000000000000000000100200300000000000000100000000100000000100000100200000000000100000000000100000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 14237
#last_grid gridRef15x423 runRef15x423

namespace Ref15x423
def rule := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 165, 166, 167, 169, 170, 171, 174, 176, 177, 179, 180, 182, 183, 184, 185, 189, 190, 191, 192, 193, 194, 195, 198, 201, 204, 205, 207, 212, 215, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 229, 231]
def split : Second.Split 13 := ⟨8,5,10,2,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100000000000100200000000000000000000000000100000100200000100200300400000100000000100200000100200000100200000000000000000000000100200300000000000000100000000100000000100000100200000000000100000000000100000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 165, 166, 167, 169, 170, 171, 174, 176, 177, 179, 180, 182, 183, 184, 185, 189, 190, 191, 192, 193, 194, 195, 198, 201, 204, 205, 207, 212, 215, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 229, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=232) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 165, 166, 167, 169, 170, 171, 174, 176, 177, 179, 180, 182, 183, 184, 185, 189, 190, 191, 192, 193, 194, 195, 198, 201, 204, 205, 207, 212, 215, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 229, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 14237 (start 24) gridRef15x423 := runRef15x423

theorem grid : Lift.gate 233 13 24 frame split 97347
    (Carrier.stop 233 schedule gridRef15x423) = true := by decide +kernel

theorem entered : Lift.Entry rule 97347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,42,47⟩ 232 24 97347
    (Carrier.stop 233 schedule gridRef15x423) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97347 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 165, 166, 167, 169, 170, 171, 174, 176, 177, 179, 180, 182, 183, 184, 185, 189, 190, 191, 192, 193, 194, 195, 198, 201, 204, 205, 207, 212, 215, 217, 218, 219, 220, 221, 222, 223, 224, 227, 228, 229, 231]

theorem transferred : RawEntry witness split 97347 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97347 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97347+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97347 frame ∧
      Highway (fun i => orbit v (97347+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x423
