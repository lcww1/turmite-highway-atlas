import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1375 229 0x1000000100000100000000100200300000000000100200300000100200300000000000100200300000100000100200300400500600000000000000000000000100200300000000000000000000000100200000000000000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 9378
#last_grid gridRef17x1375 runRef17x1375

namespace Ref17x1375
def rule := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 183, 187, 188, 189, 190, 191, 192, 193, 200, 202, 206, 207, 208, 212, 216, 217, 218, 222, 223, 225, 227]
def split : Second.Split 15 := ⟨6,1,15,6,12,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-8),.south⟩
def schedule := 0x1000000100000100000000100200300000000000100200300000100200300000000000100200300000100000100200300400500600000000000000000000000100200300000000000000000000000100200000000000000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 183, 187, 188, 189, 190, 191, 192, 193, 200, 202, 206, 207, 208, 212, 216, 217, 218, 222, 223, 225, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 183, 187, 188, 189, 190, 191, 192, 193, 200, 202, 206, 207, 208, 212, 216, 217, 218, 222, 223, 225, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 9378 (start 26) gridRef17x1375 := runRef17x1375

theorem grid : Lift.gate 229 25 26 frame split 78329
    (Carrier.stop 229 schedule gridRef17x1375) = true := by decide +kernel

theorem entered : Lift.Entry rule 78329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-21,45,41⟩ 228 26 78329
    (Carrier.stop 229 schedule gridRef17x1375) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78329 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 183, 187, 188, 189, 190, 191, 192, 193, 200, 202, 206, 207, 208, 212, 216, 217, 218, 222, 223, 225, 227]

theorem transferred : RawEntry witness split 78329 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78329 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=78329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78329+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=78329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78329 frame ∧
      Highway (fun i => orbit v (78329+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1375
