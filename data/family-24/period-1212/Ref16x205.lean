import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x205 238 0xf01000000000100000100200300000000000000000000100000100000100200000000000000000000100000000000100200000000000100200000000000100000100200000100000100000000100200300000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 13029
#last_grid gridRef16x205 runRef16x205

namespace Ref16x205
def rule := Lift.literal 237 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211, 212, 213, 214, 215, 216, 219, 221, 223, 224, 225, 226, 227, 228, 232, 234, 235]
def split : Second.Split 14 := ⟨10,12,4,1,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-16),.east⟩
def schedule := 0xf01000000000100000100200300000000000000000000100000100000100200000000000000000000100000000000100200000000000100200000000000100000100200000100000100000000100200300000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211, 212, 213, 214, 215, 216, 219, 221, 223, 224, 225, 226, 227, 228, 232, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=237) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211, 212, 213, 214, 215, 216, 219, 221, 223, 224, 225, 226, 227, 228, 232, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 13029 (start 20) gridRef16x205 := runRef16x205

theorem grid : Lift.gate 238 16 20 frame split 104124
    (Carrier.stop 238 schedule gridRef16x205) = true := by decide +kernel

theorem entered : Lift.Entry rule 104124 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,42,46⟩ 237 20 104124
    (Carrier.stop 238 schedule gridRef16x205) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104124 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104124 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211, 212, 213, 214, 215, 216, 219, 221, 223, 224, 225, 226, 227, 228, 232, 234, 235]

theorem transferred : RawEntry witness split 104124 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104124 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104124 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104124) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104124+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104124) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104124 frame ∧
      Highway (fun i => orbit v (104124+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x205
