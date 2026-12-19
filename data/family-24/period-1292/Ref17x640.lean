import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x640 193 0x1000000100200300400000100200300400000100200300000100000100200300400000100000100200000000100000100000000100000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 4524
#last_grid gridRef17x640 runRef17x640

namespace Ref17x640
def rule := Lift.literal 192 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 162, 164, 165, 168, 170, 175, 177, 181, 186, 191]
def split : Second.Split 15 := ⟨10,1,15,2,12,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000100200300400000100200300400000100200300000100000100200300400000100000100200000000100000100000000100000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 162, 164, 165, 168, 170, 175, 177, 181, 186, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=192) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 162, 164, 165, 168, 170, 175, 177, 181, 186, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 4524 (start 24) gridRef17x640 := runRef17x640

theorem grid : Lift.gate 193 23 24 frame split 42237
    (Carrier.stop 193 schedule gridRef17x640) = true := by decide +kernel

theorem entered : Lift.Entry rule 42237 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-17,32,34⟩ 192 24 42237
    (Carrier.stop 193 schedule gridRef17x640) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42237 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42237 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 162, 164, 165, 168, 170, 175, 177, 181, 186, 191]

theorem transferred : RawEntry witness split 42237 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42237 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42237 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=42237) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42237+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=42237) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42237 frame ∧
      Highway (fun i => orbit v (42237+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x640
