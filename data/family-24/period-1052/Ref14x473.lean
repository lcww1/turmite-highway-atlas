import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x473 228 0xd00000100200300400000100200000000000000100200000000100200300000000100000100200000100200000100000100200300400500000100200300000100000100200000100000100200000000000000000000000000100000000100000000100200000000000000000000000100200000000100200300000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 5996
#last_grid gridRef14x473 runRef14x473

namespace Ref14x473
def rule := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 150, 151, 154, 155, 156, 157, 158, 159, 160, 163, 164, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 179, 181, 184, 186, 190, 196, 198, 201, 204, 206, 207, 211, 212, 215, 216, 217, 218, 221, 226]
def split : Second.Split 12 := ⟨3,3,5,6,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00000100200300400000100200000000000000100200000000100200300000000100000100200000100200000100000100200300400500000100200300000100000100200000100000100200000000000000000000000000100000000100000000100200000000000000000000000100200000000100200300000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 150, 151, 154, 155, 156, 157, 158, 159, 160, 163, 164, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 179, 181, 184, 186, 190, 196, 198, 201, 204, 206, 207, 211, 212, 215, 216, 217, 218, 221, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 150, 151, 154, 155, 156, 157, 158, 159, 160, 163, 164, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 179, 181, 184, 186, 190, 196, 198, 201, 204, 206, 207, 211, 212, 215, 216, 217, 218, 221, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 5996 (start 14) gridRef14x473 := runRef14x473

theorem grid : Lift.gate 228 13 14 frame split 36841
    (Carrier.stop 228 schedule gridRef14x473) = true := by decide +kernel

theorem entered : Lift.Entry rule 36841 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-19,30,34⟩ 227 14 36841
    (Carrier.stop 228 schedule gridRef14x473) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36841 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36841 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 150, 151, 154, 155, 156, 157, 158, 159, 160, 163, 164, 166, 167, 169, 170, 171, 172, 173, 174, 175, 176, 179, 181, 184, 186, 190, 196, 198, 201, 204, 206, 207, 211, 212, 215, 216, 217, 218, 221, 226]

theorem transferred : RawEntry witness split 36841 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36841 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36841 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36841) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36841+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36841) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36841 frame ∧
      Highway (fun i => orbit v (36841+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x473
