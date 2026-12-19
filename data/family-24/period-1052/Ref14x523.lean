import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x523 253 0xd00000000000000000100000000100000000100200000000000100200000100000100200300400000100000000000000000000100000000000100200300400000100000000100000000100000100200000000100200300000000100000100200000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 11141
#last_grid gridRef14x523 runRef14x523

namespace Ref14x523
def rule := Lift.literal 252 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 231, 233, 236, 237, 238, 241, 242, 244, 245, 247, 248, 249, 250, 251]
def split : Second.Split 12 := ⟨6,3,9,3,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00000000000000000100000000100000000100200000000000100200000100000100200300400000100000000000000000000100000000000100200300400000100000000100000000100000100200000000100200300000000100000100200000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 253 schedule :=
  Lift.checked (k:=252) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 231, 233, 236, 237, 238, 241, 242, 244, 245, 247, 248, 249, 250, 251]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=252) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 231, 233, 236, 237, 238, 241, 242, 244, 245, 247, 248, 249, 250, 251]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 253 schedule 11141 (start 20) gridRef14x523 := runRef14x523

theorem grid : Lift.gate 253 21 20 frame split 96942
    (Carrier.stop 253 schedule gridRef14x523) = true := by decide +kernel

theorem entered : Lift.Entry rule 96942 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-30,42,53⟩ 252 20 96942
    (Carrier.stop 253 schedule gridRef14x523) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96942 ≤ 252 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96942 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 251 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 191, 193, 194, 198, 199, 202, 204, 205, 207, 208, 210, 215, 216, 217, 219, 220, 221, 222, 223, 224, 226, 231, 233, 236, 237, 238, 241, 242, 244, 245, 247, 248, 249, 250, 251]

theorem transferred : RawEntry witness split 96942 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96942 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96942 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=96942) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96942+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=96942) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 252 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96942 frame ∧
      Highway (fun i => orbit v (96942+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=252) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x523
