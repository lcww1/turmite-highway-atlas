import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x760 222 0xe00f00000000100000100200000100200300000000100200000000000100000000100000000100200000100200300400000000000000100000000100000000000000100000100200300000000000000100000000000000100000000000000100000100200000100000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 12567
#last_grid gridRef15x760 runRef15x760

namespace Ref15x760
def rule := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 197, 198, 200, 201, 203, 204, 205, 208, 209, 213, 216, 218, 219]
def split : Second.Split 13 := ⟨4,6,4,6,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000000100000100200000100200300000000100200000000000100000000100000000100200000100200300400000000000000100000000100000000000000100000100200300000000000000100000000000000100000000000000100000100200000100000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 197, 198, 200, 201, 203, 204, 205, 208, 209, 213, 216, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 197, 198, 200, 201, 203, 204, 205, 208, 209, 213, 216, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 12567 (start 16) gridRef15x760 := runRef15x760

theorem grid : Lift.gate 222 15 16 frame split 79903
    (Carrier.stop 222 schedule gridRef15x760) = true := by decide +kernel

theorem entered : Lift.Entry rule 79903 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,38,44⟩ 221 16 79903
    (Carrier.stop 222 schedule gridRef15x760) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79903 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79903 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 197, 198, 200, 201, 203, 204, 205, 208, 209, 213, 216, 218, 219]

theorem transferred : RawEntry witness split 79903 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79903 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79903 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79903) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79903+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79903) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79903 frame ∧
      Highway (fun i => orbit v (79903+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x760
