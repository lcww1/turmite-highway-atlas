import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1263 221 0x1001101200000100000000100000000100200000100200000000100000000100000000100000000100000100000000000000100200000000100200300000000100200000000100000000100200300400500600700800900000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5636
#last_grid gridRef17x1263 runRef17x1263

namespace Ref17x1263
def rule := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 175, 176, 179, 180, 184, 185, 188, 189, 190, 191, 193, 195, 196, 198, 199, 201, 202, 204, 205, 208, 211, 212, 214, 215, 217]
def split : Second.Split 15 := ⟨5,8,15,7,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001101200000100000000100000000100200000100200000000100000000100000000100000000100000100000000000000100200000000100200300000000100200000000100000000100200300400500600700800900000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 175, 176, 179, 180, 184, 185, 188, 189, 190, 191, 193, 195, 196, 198, 199, 201, 202, 204, 205, 208, 211, 212, 214, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 175, 176, 179, 180, 184, 185, 188, 189, 190, 191, 193, 195, 196, 198, 199, 201, 202, 204, 205, 208, 211, 212, 214, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 5636 (start 23) gridRef17x1263 := runRef17x1263

theorem grid : Lift.gate 221 23 23 frame split 54233
    (Carrier.stop 221 schedule gridRef17x1263) = true := by decide +kernel

theorem entered : Lift.Entry rule 54233 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,38,32⟩ 220 23 54233
    (Carrier.stop 221 schedule gridRef17x1263) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54233 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54233 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 172, 173, 175, 176, 179, 180, 184, 185, 188, 189, 190, 191, 193, 195, 196, 198, 199, 201, 202, 204, 205, 208, 211, 212, 214, 215, 217]

theorem transferred : RawEntry witness split 54233 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54233 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54233 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54233) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54233+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54233) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54233 frame ∧
      Highway (fun i => orbit v (54233+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1263
