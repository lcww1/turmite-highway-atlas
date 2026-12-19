import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x986 255 0xf01000000100000100000000100200000100200000100200000100200300000000100000000100000100000000100000000000100000100000000100200000000100000100200300400000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 11354
#last_grid gridRef16x986 runRef16x986

namespace Ref16x986
def rule := Lift.literal 254 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 210, 212, 213, 216, 217, 219, 221, 222, 223, 225, 226, 228, 230, 231, 233, 234, 238, 241, 244, 247, 248, 250, 252]
def split : Second.Split 14 := ⟨5,0,11,6,12,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf01000000100000100000000100200000100200000100200000100200300000000100000000100000100000000100000000000100000100000000100200000000100000100200300400000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 255 schedule :=
  Lift.checked (k:=254) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 210, 212, 213, 216, 217, 219, 221, 222, 223, 225, 226, 228, 230, 231, 233, 234, 238, 241, 244, 247, 248, 250, 252]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=254) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 210, 212, 213, 216, 217, 219, 221, 222, 223, 225, 226, 228, 230, 231, 233, 234, 238, 241, 244, 247, 248, 250, 252]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 255 schedule 11354 (start 22) gridRef16x986 := runRef16x986

theorem grid : Lift.gate 255 16 22 frame split 97241
    (Carrier.stop 255 schedule gridRef16x986) = true := by decide +kernel

theorem entered : Lift.Entry rule 97241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-26,47,43⟩ 254 22 97241
    (Carrier.stop 255 schedule gridRef16x986) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97241 ≤ 254 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97241 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 252 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 210, 212, 213, 216, 217, 219, 221, 222, 223, 225, 226, 228, 230, 231, 233, 234, 238, 241, 244, 247, 248, 250, 252]

theorem transferred : RawEntry witness split 97241 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97241 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97241 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=97241) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97241+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=97241) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 254 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97241 frame ∧
      Highway (fun i => orbit v (97241+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=254) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x986
