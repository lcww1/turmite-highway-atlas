import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x537 232 0xd00e00000000100200000100000100000100200000000100200000000100200300400500600700800000100000100000000000100000000100000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 14477
#last_grid gridRef14x537 runRef14x537

namespace Ref14x537
def rule := Lift.literal 231 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 228, 229]
def split : Second.Split 12 := ⟨6,2,8,3,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00000000100200000100000100000100200000000100200000000100200300400500600700800000100000100000000000100000000100000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 228, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=231) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 228, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 14477 (start 28) gridRef14x537 := runRef14x537

theorem grid : Lift.gate 232 16 28 frame split 107207
    (Carrier.stop 232 schedule gridRef14x537) = true := by decide +kernel

theorem entered : Lift.Entry rule 107207 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-23,55,46⟩ 231 28 107207
    (Carrier.stop 232 schedule gridRef14x537) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 107207 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 107207 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 223, 225, 228, 229]

theorem transferred : RawEntry witness split 107207 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 107207 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 107207 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=107207) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (107207+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=107207) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 107207 frame ∧
      Highway (fun i => orbit v (107207+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x537
