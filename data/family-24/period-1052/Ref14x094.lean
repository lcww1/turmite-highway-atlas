import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x094 257 0xd00e00f00000000000000000100000000000100200000100200000000000100000100000100200000000000100000100200000000000000000100000000000100200300400000100000000100000000100000100200000000100200300000000100000100200000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 11207
#last_grid gridRef14x094 runRef14x094

namespace Ref14x094
def rule := Lift.literal 256 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 226, 228, 229, 230, 233, 235, 237, 238, 239, 242, 245, 246, 247, 249, 250, 251, 252, 253]
def split : Second.Split 12 := ⟨9,3,9,0,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00f00000000000000000100000000000100200000100200000000000100000100000100200000000000100000100200000000000000000100000000000100200300400000100000000100000000100000100200000000100200300000000100000100200000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 257 schedule :=
  Lift.checked (k:=256) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 226, 228, 229, 230, 233, 235, 237, 238, 239, 242, 245, 246, 247, 249, 250, 251, 252, 253]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=256) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 226, 228, 229, 230, 233, 235, 237, 238, 239, 242, 245, 246, 247, 249, 250, 251, 252, 253]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 257 schedule 11207 (start 20) gridRef14x094 := runRef14x094

theorem grid : Lift.gate 257 21 20 frame split 95014
    (Carrier.stop 257 schedule gridRef14x094) = true := by decide +kernel

theorem entered : Lift.Entry rule 95014 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-30,42,53⟩ 256 20 95014
    (Carrier.stop 257 schedule gridRef14x094) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95014 ≤ 256 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95014 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 253 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 226, 228, 229, 230, 233, 235, 237, 238, 239, 242, 245, 246, 247, 249, 250, 251, 252, 253]

theorem transferred : RawEntry witness split 95014 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95014 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95014 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95014) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95014+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95014) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 256 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95014 frame ∧
      Highway (fun i => orbit v (95014+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=256) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x094
