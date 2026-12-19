import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x093 207 0xe00f01000000000100000000000100200000000000000000000000100200000000100200000000000100000100000100000000100200000100000000100200000100200300000100000100200000100000000000000100200300000000100000100200000100000000100200000100200000000100200300000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 5832
#last_grid gridRef15x093 runRef15x093

namespace Ref15x093
def rule := Lift.literal 206 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 130, 131, 134, 137, 138, 140, 143, 145, 146, 150, 151, 152, 153, 155, 158, 160, 164, 167, 168, 170, 173, 174, 176, 178, 180, 181, 182, 185, 186, 189, 190, 191, 192, 193, 194, 195, 198, 199, 200, 202, 203]
def split : Second.Split 13 := ⟨0,6,9,10,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00f01000000000100000000000100200000000000000000000000100200000000100200000000000100000100000100000000100200000100000000100200000100200300000100000100200000100000000000000100200300000000100000100200000100000000100200000100200000000100200300000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 130, 131, 134, 137, 138, 140, 143, 145, 146, 150, 151, 152, 153, 155, 158, 160, 164, 167, 168, 170, 173, 174, 176, 178, 180, 181, 182, 185, 186, 189, 190, 191, 192, 193, 194, 195, 198, 199, 200, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=206) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 130, 131, 134, 137, 138, 140, 143, 145, 146, 150, 151, 152, 153, 155, 158, 160, 164, 167, 168, 170, 173, 174, 176, 178, 180, 181, 182, 185, 186, 189, 190, 191, 192, 193, 194, 195, 198, 199, 200, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 5832 (start 14) gridRef15x093 := runRef15x093

theorem grid : Lift.gate 207 13 14 frame split 40493
    (Carrier.stop 207 schedule gridRef15x093) = true := by decide +kernel

theorem entered : Lift.Entry rule 40493 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-17,27,33⟩ 206 14 40493
    (Carrier.stop 207 schedule gridRef15x093) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40493 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40493 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 130, 131, 134, 137, 138, 140, 143, 145, 146, 150, 151, 152, 153, 155, 158, 160, 164, 167, 168, 170, 173, 174, 176, 178, 180, 181, 182, 185, 186, 189, 190, 191, 192, 193, 194, 195, 198, 199, 200, 202, 203]

theorem transferred : RawEntry witness split 40493 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40493 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40493 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40493) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40493+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40493) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40493 frame ∧
      Highway (fun i => orbit v (40493+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x093
