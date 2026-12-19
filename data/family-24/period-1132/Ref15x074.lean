import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x074 197 0xe00f00000000000100000000100000100000000100000100200300400000000000100200000100200000100000000100200300000000100200300000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 7537
#last_grid gridRef15x074 runRef15x074

namespace Ref15x074
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 166, 167, 169, 172, 175, 176, 177, 182, 184, 185, 187, 189, 190, 192, 193, 194]
def split : Second.Split 13 := ⟨0,5,4,10,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000000000100000000100000100000000100000100200300400000000000100200000100200000100000000100200300000000100200300000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 166, 167, 169, 172, 175, 176, 177, 182, 184, 185, 187, 189, 190, 192, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 166, 167, 169, 172, 175, 176, 177, 182, 184, 185, 187, 189, 190, 192, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 7537 (start 19) gridRef15x074 := runRef15x074

theorem grid : Lift.gate 197 13 19 frame split 60971
    (Carrier.stop 197 schedule gridRef15x074) = true := by decide +kernel

theorem entered : Lift.Entry rule 60971 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,46,34⟩ 196 19 60971
    (Carrier.stop 197 schedule gridRef15x074) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60971 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60971 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 166, 167, 169, 172, 175, 176, 177, 182, 184, 185, 187, 189, 190, 192, 193, 194]

theorem transferred : RawEntry witness split 60971 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60971 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60971 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60971) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60971+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60971) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60971 frame ∧
      Highway (fun i => orbit v (60971+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x074
