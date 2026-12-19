import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x451 210 0xd00e00f01001101200000100000100200300000100200000100200000100000000000100000100200300000100200300400000000100000000100000000000000000100200300400500000100200300000100200000000000100200000000100000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 8115
#last_grid gridRef14x451 runRef14x451

namespace Ref14x451
def rule := Lift.literal 209 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 151, 152, 153, 156, 160, 166, 167, 168, 169, 170, 172, 173, 175, 176, 181, 185, 187, 188, 189, 191, 194, 197, 201, 203]
def split : Second.Split 12 := ⟨3,1,9,6,9,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01001101200000100000100200300000100200000100200000100000000000100000100200300000100200300400000000100000000100000000000000000100200300400500000100200300000100200000000000100200000000100000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 151, 152, 153, 156, 160, 166, 167, 168, 169, 170, 172, 173, 175, 176, 181, 185, 187, 188, 189, 191, 194, 197, 201, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 151, 152, 153, 156, 160, 166, 167, 168, 169, 170, 172, 173, 175, 176, 181, 185, 187, 188, 189, 191, 194, 197, 201, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 8115 (start 20) gridRef14x451 := runRef14x451

theorem grid : Lift.gate 210 14 20 frame split 59847
    (Carrier.stop 210 schedule gridRef14x451) = true := by decide +kernel

theorem entered : Lift.Entry rule 59847 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,38,35⟩ 209 20 59847
    (Carrier.stop 210 schedule gridRef14x451) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59847 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59847 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 148, 151, 152, 153, 156, 160, 166, 167, 168, 169, 170, 172, 173, 175, 176, 181, 185, 187, 188, 189, 191, 194, 197, 201, 203]

theorem transferred : RawEntry witness split 59847 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59847 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59847 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=59847) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59847+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=59847) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59847 frame ∧
      Highway (fun i => orbit v (59847+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x451
