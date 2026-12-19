import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x342 222 0xf00000100200000000000100200000000100000000100200300000100000100000100200300000000000000000100000000000000000000100000000000100000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 19413
#last_grid gridRef16x342 runRef16x342

namespace Ref16x342
def rule := Lift.literal 221 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 190, 192, 193, 194, 195, 196, 200, 202, 204, 208, 209, 211, 212, 215, 216, 217, 220]
def split : Second.Split 14 := ⟨10,3,2,1,9,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,16),.east⟩
def schedule := 0xf00000100200000000000100200000000100000000100200300000100000100000100200300000000000000000100000000000000000000100000000000100000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 190, 192, 193, 194, 195, 196, 200, 202, 204, 208, 209, 211, 212, 215, 216, 217, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=221) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 190, 192, 193, 194, 195, 196, 200, 202, 204, 208, 209, 211, 212, 215, 216, 217, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 19413 (start 26) gridRef16x342 := runRef16x342

theorem grid : Lift.gate 222 43 26 frame split 147608
    (Carrier.stop 222 schedule gridRef16x342) = true := by decide +kernel

theorem entered : Lift.Entry rule 147608 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,52,48⟩ 221 26 147608
    (Carrier.stop 222 schedule gridRef16x342) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 147608 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 147608 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 190, 192, 193, 194, 195, 196, 200, 202, 204, 208, 209, 211, 212, 215, 216, 217, 220]

theorem transferred : RawEntry witness split 147608 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 147608 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 147608 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=147608) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (147608+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=147608) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 147608 frame ∧
      Highway (fun i => orbit v (147608+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x342
