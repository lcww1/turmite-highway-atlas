import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x709 240 0xf01000000000000100200000000100000100000000100000000000100200000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100000000000000100000100200300400500000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 22005
#last_grid gridRef16x709 runRef16x709

namespace Ref16x709
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 189, 191, 192, 193, 194, 196, 211, 212, 213, 217, 218, 219, 222, 223, 224, 226, 227, 229, 231, 232, 235, 236, 237]
def split : Second.Split 14 := ⟨3,8,4,8,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-16),.east⟩
def schedule := 0xf01000000000000100200000000100000100000000100000000000100200000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100000000000000100000100200300400500000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 189, 191, 192, 193, 194, 196, 211, 212, 213, 217, 218, 219, 222, 223, 224, 226, 227, 229, 231, 232, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 189, 191, 192, 193, 194, 196, 211, 212, 213, 217, 218, 219, 222, 223, 224, 226, 227, 229, 231, 232, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 22005 (start 25) gridRef16x709 := runRef16x709

theorem grid : Lift.gate 240 21 25 frame split 156504
    (Carrier.stop 240 schedule gridRef16x709) = true := by decide +kernel

theorem entered : Lift.Entry rule 156504 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-25,48,57⟩ 239 25 156504
    (Carrier.stop 240 schedule gridRef16x709) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 156504 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 156504 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 189, 191, 192, 193, 194, 196, 211, 212, 213, 217, 218, 219, 222, 223, 224, 226, 227, 229, 231, 232, 235, 236, 237]

theorem transferred : RawEntry witness split 156504 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 156504 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 156504 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=156504) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (156504+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=156504) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 156504 frame ∧
      Highway (fun i => orbit v (156504+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x709
