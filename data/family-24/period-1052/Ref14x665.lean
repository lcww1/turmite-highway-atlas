import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x665 210 0xd00e00f01001101201301401501600000000100200000000000100000000100000000100200000100000100000000000100000100000100200300400000100000000000000000100200300000000000100200300000100200000000000000100200000000100200300000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 4259
#last_grid gridRef14x665 runRef14x665

namespace Ref14x665
def rule := Lift.literal 209 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 149, 150, 153, 157, 158, 159, 163, 164, 165, 166, 167, 169, 174, 176, 178, 179, 180, 182, 184, 187, 188, 190, 191, 193, 194, 195, 198, 199]
def split : Second.Split 12 := ⟨4,7,2,5,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01001101201301401501600000000100200000000000100000000100000000100200000100000100000000000100000100000100200300400000100000000000000000100200300000000000100200300000100200000000000000100200000000100200300000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 149, 150, 153, 157, 158, 159, 163, 164, 165, 166, 167, 169, 174, 176, 178, 179, 180, 182, 184, 187, 188, 190, 191, 193, 194, 195, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 149, 150, 153, 157, 158, 159, 163, 164, 165, 166, 167, 169, 174, 176, 178, 179, 180, 182, 184, 187, 188, 190, 191, 193, 194, 195, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 4259 (start 12) gridRef14x665 := runRef14x665

theorem grid : Lift.gate 210 13 12 frame split 30951
    (Carrier.stop 210 schedule gridRef14x665) = true := by decide +kernel

theorem entered : Lift.Entry rule 30951 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,24,33⟩ 209 12 30951
    (Carrier.stop 210 schedule gridRef14x665) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30951 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30951 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 147, 148, 149, 150, 153, 157, 158, 159, 163, 164, 165, 166, 167, 169, 174, 176, 178, 179, 180, 182, 184, 187, 188, 190, 191, 193, 194, 195, 198, 199]

theorem transferred : RawEntry witness split 30951 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30951 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30951 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30951) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30951+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30951) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30951 frame ∧
      Highway (fun i => orbit v (30951+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x665
