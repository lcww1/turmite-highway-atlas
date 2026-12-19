import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x413 228 0xe00000000100200000100000100000000100200300400000000000000000100000000000000100200300400000100000100200300000000000000100200000100000100000100000100200300000000000000100000100000000000000100200300000000100000100000100000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 11749
#last_grid gridRef15x413 runRef15x413

namespace Ref15x413
def rule := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 173, 174, 175, 176, 180, 182, 184, 186, 189, 190, 191, 192, 196, 198, 203, 204, 205, 206, 208, 209, 210, 211, 212, 217, 218, 220, 222, 225, 226]
def split : Second.Split 13 := ⟨2,5,7,8,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000100200000100000100000000100200300400000000000000000100000000000000100200300400000100000100200300000000000000100200000100000100000100000100200300000000000000100000100000000000000100200300000000100000100000100000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 173, 174, 175, 176, 180, 182, 184, 186, 189, 190, 191, 192, 196, 198, 203, 204, 205, 206, 208, 209, 210, 211, 212, 217, 218, 220, 222, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 173, 174, 175, 176, 180, 182, 184, 186, 189, 190, 191, 192, 196, 198, 203, 204, 205, 206, 208, 209, 210, 211, 212, 217, 218, 220, 222, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 11749 (start 21) gridRef15x413 := runRef15x413

theorem grid : Lift.gate 228 15 21 frame split 76519
    (Carrier.stop 228 schedule gridRef15x413) = true := by decide +kernel

theorem entered : Lift.Entry rule 76519 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,43,36⟩ 227 21 76519
    (Carrier.stop 228 schedule gridRef15x413) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76519 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76519 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 173, 174, 175, 176, 180, 182, 184, 186, 189, 190, 191, 192, 196, 198, 203, 204, 205, 206, 208, 209, 210, 211, 212, 217, 218, 220, 222, 225, 226]

theorem transferred : RawEntry witness split 76519 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76519 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76519 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76519) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76519+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76519) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76519 frame ∧
      Highway (fun i => orbit v (76519+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x413
