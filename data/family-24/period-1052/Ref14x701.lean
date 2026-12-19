import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x701 199 0xd00e00000000000100000000000000100200000000000100200000000000000000000000100000100000000000100000000000100200300000100000000000100000000100000000100000100200300000000100000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 4343
#last_grid gridRef14x701 runRef14x701

namespace Ref14x701
def rule := Lift.literal 198 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 189, 190, 191, 192, 194, 195, 196]
def split : Second.Split 12 := ⟨4,9,12,5,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xd00e00000000000100000000000000100200000000000100200000000000000000000000100000100000000000100000000000100200300000100000000000100000000100000000100000100200300000000100000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 189, 190, 191, 192, 194, 195, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=198) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 189, 190, 191, 192, 194, 195, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 4343 (start 17) gridRef14x701 := runRef14x701

theorem grid : Lift.gate 199 13 17 frame split 43359
    (Carrier.stop 199 schedule gridRef14x701) = true := by decide +kernel

theorem entered : Lift.Entry rule 43359 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-22,33,36⟩ 198 17 43359
    (Carrier.stop 199 schedule gridRef14x701) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43359 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43359 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 189, 190, 191, 192, 194, 195, 196]

theorem transferred : RawEntry witness split 43359 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43359 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43359 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=43359) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43359+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=43359) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43359 frame ∧
      Highway (fun i => orbit v (43359+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x701
