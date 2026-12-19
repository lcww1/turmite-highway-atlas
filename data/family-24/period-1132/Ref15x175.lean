import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x175 203 0xe00000100000100200300400000000100000000100000000000100200000100000100000100200000000100200000000000000000000000000100000100200300400000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 6864
#last_grid gridRef15x175 runRef15x175

namespace Ref15x175
def rule := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 187, 188, 190, 191, 193, 194, 199, 201]
def split : Second.Split 13 := ⟨9,11,6,1,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000100000100200300400000000100000000100000000000100200000100000100000100200000000100200000000000000000000000000100000100200300400000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 187, 188, 190, 191, 193, 194, 199, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 187, 188, 190, 191, 193, 194, 199, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 6864 (start 21) gridRef15x175 := runRef15x175

theorem grid : Lift.gate 203 13 21 frame split 49317
    (Carrier.stop 203 schedule gridRef15x175) = true := by decide +kernel

theorem entered : Lift.Entry rule 49317 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-13,34,33⟩ 202 21 49317
    (Carrier.stop 203 schedule gridRef15x175) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49317 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49317 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 187, 188, 190, 191, 193, 194, 199, 201]

theorem transferred : RawEntry witness split 49317 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49317 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49317 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49317) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49317+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49317) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49317 frame ∧
      Highway (fun i => orbit v (49317+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x175
