import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1312 237 0x1000000100000100200000100000100200000100200300000000000100200000000100200000000000100000100000000000000000000000000100200000100200000100000000000000000000100000100000100000100000100200000000100000100000000100000100000000000100000100200300000100000100200000100200300400000100000000000100200000100000100200300000000000000000100000000100200300000100200300000100200000000100000000000000100200000000100200000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 16255
#last_grid gridRef17x1312 runRef17x1312

namespace Ref17x1312
def rule := Lift.literal 236 [15, 32, 49, 66, 83, 99, 100, 103, 106, 107, 110, 111, 112, 113, 115, 116, 119, 123, 127, 128, 130, 131, 132, 133, 134, 138, 140, 143, 144, 145, 147, 152, 155, 157, 161, 163, 164, 165, 167, 169, 170, 172, 174, 175, 178, 180, 182, 184, 186, 187, 188, 189, 190, 191, 193, 196, 199, 200, 201, 202, 203, 204, 205, 206, 208, 210, 211, 212, 215, 216, 219, 220, 221, 225, 228, 230, 233, 235]
def split : Second.Split 15 := ⟨5,12,0,7,1,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-1),.west⟩
def schedule := 0x1000000100000100200000100000100200000100200300000000000100200000000100200000000000100000100000000000000000000000000100200000100200000100000000000000000000100000100000100000100000100200000000100000100000000100000100000000000100000100200300000100000100200000100200300400000100000000000100200000100000100200300000000000000000100000000100200300000100200300000100200000000100000000000000100200000000100200000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 106, 107, 110, 111, 112, 113, 115, 116, 119, 123, 127, 128, 130, 131, 132, 133, 134, 138, 140, 143, 144, 145, 147, 152, 155, 157, 161, 163, 164, 165, 167, 169, 170, 172, 174, 175, 178, 180, 182, 184, 186, 187, 188, 189, 190, 191, 193, 196, 199, 200, 201, 202, 203, 204, 205, 206, 208, 210, 211, 212, 215, 216, 219, 220, 221, 225, 228, 230, 233, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 106, 107, 110, 111, 112, 113, 115, 116, 119, 123, 127, 128, 130, 131, 132, 133, 134, 138, 140, 143, 144, 145, 147, 152, 155, 157, 161, 163, 164, 165, 167, 169, 170, 172, 174, 175, 178, 180, 182, 184, 186, 187, 188, 189, 190, 191, 193, 196, 199, 200, 201, 202, 203, 204, 205, 206, 208, 210, 211, 212, 215, 216, 219, 220, 221, 225, 228, 230, 233, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 16255 (start 24) gridRef17x1312 := runRef17x1312

theorem grid : Lift.gate 237 42 24 frame split 137954
    (Carrier.stop 237 schedule gridRef17x1312) = true := by decide +kernel

theorem entered : Lift.Entry rule 137954 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-33,42,63⟩ 236 24 137954
    (Carrier.stop 237 schedule gridRef17x1312) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 137954 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 137954 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [15, 32, 49, 66, 83, 99, 100, 103, 106, 107, 110, 111, 112, 113, 115, 116, 119, 123, 127, 128, 130, 131, 132, 133, 134, 138, 140, 143, 144, 145, 147, 152, 155, 157, 161, 163, 164, 165, 167, 169, 170, 172, 174, 175, 178, 180, 182, 184, 186, 187, 188, 189, 190, 191, 193, 196, 199, 200, 201, 202, 203, 204, 205, 206, 208, 210, 211, 212, 215, 216, 219, 220, 221, 225, 228, 230, 233, 235]

theorem transferred : RawEntry witness split 137954 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 137954 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 137954 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=137954) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (137954+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=137954) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 137954 frame ∧
      Highway (fun i => orbit v (137954+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1312
