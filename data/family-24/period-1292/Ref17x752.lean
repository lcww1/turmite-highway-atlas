import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x752 222 0x1000000000100200000000000000000000000000000000100000100200300400500600000000000000000000100000100200000000100200000100000100000000100000100200300000000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 6278
#last_grid gridRef17x752 runRef17x752

namespace Ref17x752
def rule := Lift.literal 221 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 177, 179, 180, 182, 184, 187, 188, 191, 193, 194, 195, 196, 197, 198, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220]
def split : Second.Split 15 := ⟨9,8,15,3,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000000100200000000000000000000000000000000100000100200300400500600000000000000000000100000100200000000100200000100000100000000100000100200300000000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 177, 179, 180, 182, 184, 187, 188, 191, 193, 194, 195, 196, 197, 198, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 177, 179, 180, 182, 184, 187, 188, 191, 193, 194, 195, 196, 197, 198, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 6278 (start 23) gridRef17x752 := runRef17x752

theorem grid : Lift.gate 222 21 23 frame split 51929
    (Carrier.stop 222 schedule gridRef17x752) = true := by decide +kernel

theorem entered : Lift.Entry rule 51929 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,36,32⟩ 221 23 51929
    (Carrier.stop 222 schedule gridRef17x752) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51929 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51929 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 177, 179, 180, 182, 184, 187, 188, 191, 193, 194, 195, 196, 197, 198, 205, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220]

theorem transferred : RawEntry witness split 51929 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51929 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51929 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=51929) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51929+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=51929) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51929 frame ∧
      Highway (fun i => orbit v (51929+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x752
