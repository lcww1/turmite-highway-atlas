import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x656 177 0x1000000000100200300000100000100200300400500000100200300000000100000000000000100200300000000000000100200300400000000100200000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 2969
#last_grid gridRef17x656 runRef17x656

namespace Ref17x656
def rule := Lift.literal 176 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 168, 170, 174, 175]
def split : Second.Split 15 := ⟨2,13,0,10,0,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0x1000000000100200300000100000100200300400500000100200300000000100000000000000100200300000000000000100200300400000000100200000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 168, 170, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=176) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 168, 170, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 2969 (start 22) gridRef17x656 := runRef17x656

theorem grid : Lift.gate 177 19 22 frame split 29015
    (Carrier.stop 177 schedule gridRef17x656) = true := by decide +kernel

theorem entered : Lift.Entry rule 29015 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-12,30,25⟩ 176 22 29015
    (Carrier.stop 177 schedule gridRef17x656) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29015 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29015 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 168, 170, 174, 175]

theorem transferred : RawEntry witness split 29015 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29015 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29015 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=29015) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29015+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=29015) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29015 frame ∧
      Highway (fun i => orbit v (29015+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x656
