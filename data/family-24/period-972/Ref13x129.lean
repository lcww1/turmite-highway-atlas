import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x129 205 0xc00000100200000100200300000000100000100200300000000100200000000000100200000000100200000100200000100200300000000100200300400500000000100200300400000000000100200300000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 7181
#last_grid gridRef13x129 runRef13x129

namespace Ref13x129
def rule := Lift.literal 204 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 155, 156, 161, 162, 168, 169, 173, 176, 179, 180, 183, 184, 185, 188, 189, 193, 195, 196, 200, 203]
def split : Second.Split 11 := ⟨7,9,2,1,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000100200000100200300000000100000100200300000000100200000000000100200000000100200000100200000100200300000000100200300400500000000100200300400000000000100200300000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 155, 156, 161, 162, 168, 169, 173, 176, 179, 180, 183, 184, 185, 188, 189, 193, 195, 196, 200, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 155, 156, 161, 162, 168, 169, 173, 176, 179, 180, 183, 184, 185, 188, 189, 193, 195, 196, 200, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 7181 (start 15) gridRef13x129 := runRef13x129

theorem grid : Lift.gate 205 15 15 frame split 60143
    (Carrier.stop 205 schedule gridRef13x129) = true := by decide +kernel

theorem entered : Lift.Entry rule 60143 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-22,41,39⟩ 204 15 60143
    (Carrier.stop 205 schedule gridRef13x129) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60143 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60143 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 155, 156, 161, 162, 168, 169, 173, 176, 179, 180, 183, 184, 185, 188, 189, 193, 195, 196, 200, 203]

theorem transferred : RawEntry witness split 60143 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60143 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60143 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=60143) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60143+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=60143) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60143 frame ∧
      Highway (fun i => orbit v (60143+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x129
