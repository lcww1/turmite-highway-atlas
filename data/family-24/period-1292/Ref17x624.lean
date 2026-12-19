import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x624 182 0x1000000100200000000000000000000000000000000100000000100200300000100000100200300400000000000100200300000100200300000100000100200000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 4105
#last_grid gridRef17x624 runRef17x624

namespace Ref17x624
def rule := Lift.literal 181 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 142, 144, 148, 152, 153, 154, 159, 161, 165, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180]
def split : Second.Split 15 := ⟨2,11,0,10,2,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0x1000000100200000000000000000000000000000000100000000100200300000100000100200300400000000000100200300000100200300000100000100200000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 142, 144, 148, 152, 153, 154, 159, 161, 165, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=181) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 142, 144, 148, 152, 153, 154, 159, 161, 165, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 4105 (start 22) gridRef17x624 := runRef17x624

theorem grid : Lift.gate 182 19 22 frame split 40295
    (Carrier.stop 182 schedule gridRef17x624) = true := by decide +kernel

theorem entered : Lift.Entry rule 40295 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-12,30,31⟩ 181 22 40295
    (Carrier.stop 182 schedule gridRef17x624) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40295 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40295 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 142, 144, 148, 152, 153, 154, 159, 161, 165, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180]

theorem transferred : RawEntry witness split 40295 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40295 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40295 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=40295) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40295+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=40295) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40295 frame ∧
      Highway (fun i => orbit v (40295+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x624
