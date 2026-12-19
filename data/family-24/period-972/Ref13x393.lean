import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x393 201 0xc00d00e00f01000000100200000000100000000000000100200000100200300400500600700800900000000000100200000000000100200300400000100000000100200000000000100200000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 13 "" 16384 6231
#last_grid gridRef13x393 runRef13x393

namespace Ref13x393
def rule := Lift.literal 200 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 158, 159, 161, 166, 167, 168, 171, 172, 173, 183, 186, 187, 188, 189, 191, 192, 195]
def split : Second.Split 11 := ⟨5,7,2,3,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00e00f01000000100200000000100000000000000100200000100200300400500600700800900000000000100200000000000100200300400000100000000100200000000000100200000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 158, 159, 161, 166, 167, 168, 171, 172, 173, 183, 186, 187, 188, 189, 191, 192, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=200) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 158, 159, 161, 166, 167, 168, 171, 172, 173, 183, 186, 187, 188, 189, 191, 192, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 6231 (start 13) gridRef13x393 := runRef13x393

theorem grid : Lift.gate 201 15 13 frame split 54415
    (Carrier.stop 201 schedule gridRef13x393) = true := by decide +kernel

theorem entered : Lift.Entry rule 54415 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-22,36,43⟩ 200 13 54415
    (Carrier.stop 201 schedule gridRef13x393) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54415 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54415 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 158, 159, 161, 166, 167, 168, 171, 172, 173, 183, 186, 187, 188, 189, 191, 192, 195]

theorem transferred : RawEntry witness split 54415 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54415 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54415 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54415) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54415+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54415) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54415 frame ∧
      Highway (fun i => orbit v (54415+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x393
