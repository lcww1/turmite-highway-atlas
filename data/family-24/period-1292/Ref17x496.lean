import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x496 205 0x1000000100000000000100200300400500000100000000000100000100000100000000100000100200300000000000100000100000100000100000100200000100200000000100000000100200000100000000000100200000000000000000100000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 4883
#last_grid gridRef17x496 runRef17x496

namespace Ref17x496
def rule := Lift.literal 204 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 156, 157, 159, 160, 163, 166, 168, 170, 172, 174, 175, 176, 180, 182, 183, 185, 187, 189, 190, 191, 193, 199, 200, 201, 203]
def split : Second.Split 15 := ⟨2,3,0,10,10,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0x1000000100000000000100200300400500000100000000000100000100000100000000100000100200300000000000100000100000100000100000100200000100200000000100000000100200000100000000000100200000000000000000100000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 156, 157, 159, 160, 163, 166, 168, 170, 172, 174, 175, 176, 180, 182, 183, 185, 187, 189, 190, 191, 193, 199, 200, 201, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=204) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 156, 157, 159, 160, 163, 166, 168, 170, 172, 174, 175, 176, 180, 182, 183, 185, 187, 189, 190, 191, 193, 199, 200, 201, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 4883 (start 25) gridRef17x496 := runRef17x496

theorem grid : Lift.gate 205 18 25 frame split 48887
    (Carrier.stop 205 schedule gridRef17x496) = true := by decide +kernel

theorem entered : Lift.Entry rule 48887 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-13,34,35⟩ 204 25 48887
    (Carrier.stop 205 schedule gridRef17x496) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48887 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48887 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 156, 157, 159, 160, 163, 166, 168, 170, 172, 174, 175, 176, 180, 182, 183, 185, 187, 189, 190, 191, 193, 199, 200, 201, 203]

theorem transferred : RawEntry witness split 48887 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48887 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48887 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=48887) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48887+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=48887) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48887 frame ∧
      Highway (fun i => orbit v (48887+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x496
