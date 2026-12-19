import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x427 213 0xe00f00000000100000100000000000100000000100000100200300000100000000100000000000100000100200000000000100000000100000000000100000100000100200000000000100000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 30 "" 16384 12255
#last_grid gridRef15x427 runRef15x427

namespace Ref15x427
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 171, 173, 174, 175, 177, 178, 180, 181, 182, 185, 187, 188, 189, 191, 192, 194, 198, 200, 201, 203, 204, 205, 207, 209, 210]
def split : Second.Split 13 := ⟨2,6,7,8,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f00000000100000100000000000100000000100000100200300000100000000100000000000100000100200000000000100000000100000000000100000100000100200000000000100000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 171, 173, 174, 175, 177, 178, 180, 181, 182, 185, 187, 188, 189, 191, 192, 194, 198, 200, 201, 203, 204, 205, 207, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 171, 173, 174, 175, 177, 178, 180, 181, 182, 185, 187, 188, 189, 191, 192, 194, 198, 200, 201, 203, 204, 205, 207, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 12255 (start 30) gridRef15x427 := runRef15x427

theorem grid : Lift.gate 213 14 30 frame split 85735
    (Carrier.stop 213 schedule gridRef15x427) = true := by decide +kernel

theorem entered : Lift.Entry rule 85735 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-15,44,41⟩ 212 30 85735
    (Carrier.stop 213 schedule gridRef15x427) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85735 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85735 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 171, 173, 174, 175, 177, 178, 180, 181, 182, 185, 187, 188, 189, 191, 192, 194, 198, 200, 201, 203, 204, 205, 207, 209, 210]

theorem transferred : RawEntry witness split 85735 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85735 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85735 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85735) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85735+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85735) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85735 frame ∧
      Highway (fun i => orbit v (85735+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x427
