import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1127 240 0xf00000100200000000000000100200300400500000100200000000100000000000000100000000100200000000100200000100000000100200300000000100000100200000100000100200000100200300000100000100200300000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 27 "" 16384 25570
#last_grid gridRef16x1127 runRef16x1127

namespace Ref16x1127
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 204, 205, 207, 210, 211, 214, 215, 217, 218, 219, 220, 222, 223, 226, 232, 233, 234, 235, 238]
def split : Second.Split 14 := ⟨6,2,12,5,10,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(29,15),.east⟩
def schedule := 0xf00000100200000000000000100200300400500000100200000000100000000000000100000000100200000000100200000100000000100200300000000100000100200000100000100200000100200300000100000100200300000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 204, 205, 207, 210, 211, 214, 215, 217, 218, 219, 220, 222, 223, 226, 232, 233, 234, 235, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 204, 205, 207, 210, 211, 214, 215, 217, 218, 219, 220, 222, 223, 226, 232, 233, 234, 235, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 25570 (start 27) gridRef16x1127 := runRef16x1127

theorem grid : Lift.gate 240 43 27 frame split 166766
    (Carrier.stop 240 schedule gridRef16x1127) = true := by decide +kernel

theorem entered : Lift.Entry rule 166766 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-16,54,50⟩ 239 27 166766
    (Carrier.stop 240 schedule gridRef16x1127) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 166766 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 166766 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 204, 205, 207, 210, 211, 214, 215, 217, 218, 219, 220, 222, 223, 226, 232, 233, 234, 235, 238]

theorem transferred : RawEntry witness split 166766 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 166766 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 166766 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=166766) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (166766+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=166766) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 166766 frame ∧
      Highway (fun i => orbit v (166766+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1127
