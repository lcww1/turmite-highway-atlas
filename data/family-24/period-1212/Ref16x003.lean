import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x003 241 0xf01000000000100000100000000100000100000100000100000000100200300400000100200000000100000100000000000100000100000000100000000000100200300400000000000100000000000000000100200000100200000000000100000100000000000000000100000000000000100000100000000000000100000100000000000000100000000100200300400000000000100200000000000100200300400000100200300400500000000000000000000000100200000000000000100000000000000000100000000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 14359
#last_grid gridRef16x003 runRef16x003

namespace Ref16x003
def rule := Lift.literal 240 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 208, 209, 210, 212, 214, 215, 218, 223, 224, 226, 228, 230, 232, 233, 235, 237, 238]
def split : Second.Split 14 := ⟨0,0,3,11,12,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-22),.east⟩
def schedule := 0xf01000000000100000100000000100000100000100000100000000100200300400000100200000000100000100000000000100000100000000100000000000100200300400000000000100000000000000000100200000100200000000000100000100000000000000000100000000000000100000100000000000000100000100000000000000100000000100200300400000000000100200000000000100200300400000100200300400500000000000000000000000100200000000000000100000000000000000100000000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 208, 209, 210, 212, 214, 215, 218, 223, 224, 226, 228, 230, 232, 233, 235, 237, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=240) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 208, 209, 210, 212, 214, 215, 218, 223, 224, 226, 228, 230, 232, 233, 235, 237, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 14359 (start 21) gridRef16x003 := runRef16x003

theorem grid : Lift.gate 241 15 21 frame split 95116
    (Carrier.stop 241 schedule gridRef16x003) = true := by decide +kernel

theorem entered : Lift.Entry rule 95116 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-25,44,45⟩ 240 21 95116
    (Carrier.stop 241 schedule gridRef16x003) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95116 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95116 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 208, 209, 210, 212, 214, 215, 218, 223, 224, 226, 228, 230, 232, 233, 235, 237, 238]

theorem transferred : RawEntry witness split 95116 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95116 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95116 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=95116) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95116+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=95116) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95116 frame ∧
      Highway (fun i => orbit v (95116+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x003
