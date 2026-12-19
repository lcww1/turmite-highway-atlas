import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x144 232 0x1000000100200000100000000000000100200000100200300400500600700800900a00b00c00d00e00000000100200000000000100000000100200000100000000000000100000000100000100000100000000000100200000000100200300400500600700800900000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 6357
#last_grid gridRef17x144 runRef17x144

namespace Ref17x144
def rule := Lift.literal 231 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 178, 180, 182, 184, 185, 187, 188, 189, 190, 192, 195, 196, 198, 199, 200, 203, 204, 219, 222, 223, 224, 225, 227, 230]
def split : Second.Split 15 := ⟨0,9,0,12,4,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0x1000000100200000100000000000000100200000100200300400500600700800900a00b00c00d00e00000000100200000000000100000000100200000100000000000000100000000100000100000100000000000100200000000100200300400500600700800900000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 178, 180, 182, 184, 185, 187, 188, 189, 190, 192, 195, 196, 198, 199, 200, 203, 204, 219, 222, 223, 224, 225, 227, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=231) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 178, 180, 182, 184, 185, 187, 188, 189, 190, 192, 195, 196, 198, 199, 200, 203, 204, 219, 222, 223, 224, 225, 227, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 6357 (start 25) gridRef17x144 := runRef17x144

theorem grid : Lift.gate 232 19 25 frame split 55283
    (Carrier.stop 232 schedule gridRef17x144) = true := by decide +kernel

theorem entered : Lift.Entry rule 55283 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,39,33⟩ 231 25 55283
    (Carrier.stop 232 schedule gridRef17x144) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55283 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55283 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 176, 177, 178, 180, 182, 184, 185, 187, 188, 189, 190, 192, 195, 196, 198, 199, 200, 203, 204, 219, 222, 223, 224, 225, 227, 230]

theorem transferred : RawEntry witness split 55283 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55283 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55283 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55283) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55283+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55283) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55283 frame ∧
      Highway (fun i => orbit v (55283+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x144
