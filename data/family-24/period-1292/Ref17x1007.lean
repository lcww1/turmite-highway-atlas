import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1007 240 0x1000000100200000100000000100200300000100200300000000000100200000100200000100200300000000000000000100200300400500000000100000100200000100000100200000000100000100200300400500000000100200300000000100200300000100000000000100000000100000000000100200300400000100000000000100000000100200000000100200000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 44 "" 16384 12243
#last_grid gridRef17x1007 runRef17x1007

namespace Ref17x1007
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 152, 153, 154, 156, 161, 162, 163, 165, 166, 168, 169, 170, 172, 176, 177, 181, 182, 188, 190, 191, 194, 196, 199, 201, 202, 208, 209, 210, 211, 212, 216, 219, 222, 223, 224, 228, 232, 233, 235, 238]
def split : Second.Split 15 := ⟨4,6,15,8,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000100200000100000000100200300000100200300000000000100200000100200000100200300000000000000000100200300400500000000100000100200000100000100200000000100000100200300400500000000100200300000000100200300000100000000000100000000100000000000100200300400000100000000000100000000100200000000100200000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 152, 153, 154, 156, 161, 162, 163, 165, 166, 168, 169, 170, 172, 176, 177, 181, 182, 188, 190, 191, 194, 196, 199, 201, 202, 208, 209, 210, 211, 212, 216, 219, 222, 223, 224, 228, 232, 233, 235, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 152, 153, 154, 156, 161, 162, 163, 165, 166, 168, 169, 170, 172, 176, 177, 181, 182, 188, 190, 191, 194, 196, 199, 201, 202, 208, 209, 210, 211, 212, 216, 219, 222, 223, 224, 228, 232, 233, 235, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 12243 (start 44) gridRef17x1007 := runRef17x1007

theorem grid : Lift.gate 240 13 44 frame split 121471
    (Carrier.stop 240 schedule gridRef17x1007) = true := by decide +kernel

theorem entered : Lift.Entry rule 121471 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-40,-20,73,37⟩ 239 44 121471
    (Carrier.stop 240 schedule gridRef17x1007) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 121471 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 121471 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 152, 153, 154, 156, 161, 162, 163, 165, 166, 168, 169, 170, 172, 176, 177, 181, 182, 188, 190, 191, 194, 196, 199, 201, 202, 208, 209, 210, 211, 212, 216, 219, 222, 223, 224, 228, 232, 233, 235, 238]

theorem transferred : RawEntry witness split 121471 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 121471 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 121471 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=121471) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (121471+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=121471) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 121471 frame ∧
      Highway (fun i => orbit v (121471+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1007
