import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x460 214 0xd00000000100000100200000100000000100200300400000100200000100000100000100200300000000000100200000100000000000100000100000100200000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 4896
#last_grid gridRef14x460 runRef14x460

namespace Ref14x460
def rule := Lift.literal 213 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 176, 178, 179, 180, 182, 185, 186, 187, 191, 193, 195, 198, 203, 204, 206, 209, 211, 212]
def split : Second.Split 12 := ⟨3,2,5,6,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00000000100000100200000100000000100200300400000100200000100000100000100200300000000000100200000100000000000100000100000100200000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 176, 178, 179, 180, 182, 185, 186, 187, 191, 193, 195, 198, 203, 204, 206, 209, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 176, 178, 179, 180, 182, 185, 186, 187, 191, 193, 195, 198, 203, 204, 206, 209, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 4896 (start 15) gridRef14x460 := runRef14x460

theorem grid : Lift.gate 214 13 15 frame split 36873
    (Carrier.stop 214 schedule gridRef14x460) = true := by decide +kernel

theorem entered : Lift.Entry rule 36873 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-21,30,29⟩ 213 15 36873
    (Carrier.stop 214 schedule gridRef14x460) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36873 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36873 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 176, 178, 179, 180, 182, 185, 186, 187, 191, 193, 195, 198, 203, 204, 206, 209, 211, 212]

theorem transferred : RawEntry witness split 36873 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36873 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36873 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36873) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36873+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36873) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36873 frame ∧
      Highway (fun i => orbit v (36873+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x460
