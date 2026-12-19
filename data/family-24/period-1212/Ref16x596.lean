import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x596 240 0xf01001101200000000100200300400000100200000000000000000000000100000000100200300000000000000100200300000100000000100000000000100200300400000000000100000000000000000100200000100200000000000100000100000000000000000100000000000000100000100000000000000100000100000000000000100000000100200300400000000000100200000000000100200300400000100200300400500000000000000000000000100200000000000000100000000000000000100000000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 19660
#last_grid gridRef16x596 runRef16x596

namespace Ref16x596
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 210, 211, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 234, 235]
def split : Second.Split 14 := ⟨3,0,11,8,12,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-21),.east⟩
def schedule := 0xf01001101200000000100200300400000100200000000000000000000000100000000100200300000000000000100200300000100000000100000000000100200300400000000000100000000000000000100200000100200000000000100000100000000000000000100000000000000100000100000000000000100000100000000000000100000000100200300400000000000100200000000000100200300400000100200300400500000000000000000000000100200000000000000100000000000000000100000000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 210, 211, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 210, 211, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 19660 (start 25) gridRef16x596 := runRef16x596

theorem grid : Lift.gate 240 19 25 frame split 129902
    (Carrier.stop 240 schedule gridRef16x596) = true := by decide +kernel

theorem entered : Lift.Entry rule 129902 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-28,52,48⟩ 239 25 129902
    (Carrier.stop 240 schedule gridRef16x596) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 129902 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 129902 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 210, 211, 212, 213, 217, 218, 220, 221, 222, 223, 224, 225, 226, 229, 234, 235]

theorem transferred : RawEntry witness split 129902 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 129902 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 129902 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=129902) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (129902+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=129902) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 129902 frame ∧
      Highway (fun i => orbit v (129902+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x596
