import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x498 240 0xd00e00000000100200300000100200000000000100000100000100000100200000000100200000000100200300400500600700800000100000100000000000100000000100000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 13337
#last_grid gridRef14x498 runRef14x498

namespace Ref14x498
def rule := Lift.literal 239 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 227, 228, 229, 232, 236, 237]
def split : Second.Split 12 := ⟨6,5,8,3,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00000000100200300000100200000000000100000100000100000100200000000100200000000100200300400500600700800000100000100000000000100000000100000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 227, 228, 229, 232, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=239) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 227, 228, 229, 232, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 13337 (start 28) gridRef14x498 := runRef14x498

theorem grid : Lift.gate 240 16 28 frame split 99883
    (Carrier.stop 240 schedule gridRef14x498) = true := by decide +kernel

theorem entered : Lift.Entry rule 99883 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-23,55,42⟩ 239 28 99883
    (Carrier.stop 240 schedule gridRef14x498) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99883 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99883 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 227, 228, 229, 232, 236, 237]

theorem transferred : RawEntry witness split 99883 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99883 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99883 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99883) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99883+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99883) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99883 frame ∧
      Highway (fun i => orbit v (99883+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x498
