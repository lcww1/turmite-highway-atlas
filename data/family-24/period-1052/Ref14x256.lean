import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x256 251 0xd00e00f01001101201301400000100000100000000100000100000100200000000100200300000100200300000000100200300000100200000100000100200300000000100200000100200300000100200000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 16811
#last_grid gridRef14x256 runRef14x256

namespace Ref14x256
def rule := Lift.literal 250 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 220, 221, 225, 229, 230, 233, 235, 237, 238, 240, 242]
def split : Second.Split 12 := ⟨8,2,3,1,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xd00e00f01001101201301400000100000100000000100000100000100200000000100200300000100200300000000100200300000100200000100000100200300000000100200000100200300000100200000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 220, 221, 225, 229, 230, 233, 235, 237, 238, 240, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=250) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 220, 221, 225, 229, 230, 233, 235, 237, 238, 240, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 16811 (start 26) gridRef14x256 := runRef14x256

theorem grid : Lift.gate 251 13 26 frame split 115287
    (Carrier.stop 251 schedule gridRef14x256) = true := by decide +kernel

theorem entered : Lift.Entry rule 115287 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-22,51,56⟩ 250 26 115287
    (Carrier.stop 251 schedule gridRef14x256) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115287 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115287 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 220, 221, 225, 229, 230, 233, 235, 237, 238, 240, 242]

theorem transferred : RawEntry witness split 115287 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115287 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115287 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=115287) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115287+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=115287) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115287 frame ∧
      Highway (fun i => orbit v (115287+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x256
