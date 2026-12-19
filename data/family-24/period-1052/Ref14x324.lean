import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x324 179 0xd00e00000000100000100000000100200000000000100200000100000000000100000000100000000100000000100200000000100000000000000000100000100200300400500600700800000100200000100000000000100200000000000000100200300000100200300000100000100200300000000100000000000000000000100200300000100200000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 8667
#last_grid gridRef14x324 runRef14x324

namespace Ref14x324
def rule := Lift.literal 178 [12, 26, 40, 54, 68, 81, 84, 85, 86, 89, 93, 94, 95, 96, 97, 98, 100, 101, 105, 107, 111, 115, 116, 117, 118, 121, 122, 123, 125, 128, 137, 139, 140, 141, 142, 143, 145, 146, 149, 150, 152, 153, 155, 156, 158, 159, 160, 162, 165, 166, 167, 170, 171, 173, 175, 176]
def split : Second.Split 12 := ⟨2,2,12,7,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,24),.north⟩
def schedule := 0xd00e00000000100000100000000100200000000000100200000100000000000100000000100000000100000000100200000000100000000000000000100000100200300400500600700800000100200000100000000000100200000000000000100200300000100200300000100000100200300000000100000000000000000000100200300000100200000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 84, 85, 86, 89, 93, 94, 95, 96, 97, 98, 100, 101, 105, 107, 111, 115, 116, 117, 118, 121, 122, 123, 125, 128, 137, 139, 140, 141, 142, 143, 145, 146, 149, 150, 152, 153, 155, 156, 158, 159, 160, 162, 165, 166, 167, 170, 171, 173, 175, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 84, 85, 86, 89, 93, 94, 95, 96, 97, 98, 100, 101, 105, 107, 111, 115, 116, 117, 118, 121, 122, 123, 125, 128, 137, 139, 140, 141, 142, 143, 145, 146, 149, 150, 152, 153, 155, 156, 158, 159, 160, 162, 165, 166, 167, 170, 171, 173, 175, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 8667 (start 21) gridRef14x324 := runRef14x324

theorem grid : Lift.gate 179 13 21 frame split 69909
    (Carrier.stop 179 schedule gridRef14x324) = true := by decide +kernel

theorem entered : Lift.Entry rule 69909 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,45,43⟩ 178 21 69909
    (Carrier.stop 179 schedule gridRef14x324) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69909 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69909 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [12, 26, 40, 54, 68, 81, 84, 85, 86, 89, 93, 94, 95, 96, 97, 98, 100, 101, 105, 107, 111, 115, 116, 117, 118, 121, 122, 123, 125, 128, 137, 139, 140, 141, 142, 143, 145, 146, 149, 150, 152, 153, 155, 156, 158, 159, 160, 162, 165, 166, 167, 170, 171, 173, 175, 176]

theorem transferred : RawEntry witness split 69909 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69909 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69909 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=69909) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69909+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=69909) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69909 frame ∧
      Highway (fun i => orbit v (69909+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x324
