import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x841 238 0xf00000000100000000000100200300000100200300000000100000000000100200000000000000100200300400000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 6750
#last_grid gridRef16x841 runRef16x841

namespace Ref16x841
def rule := Lift.literal 237 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 215, 218, 219, 220, 222, 223, 227, 231, 232, 233, 235, 236]
def split : Second.Split 14 := ⟨4,4,1,7,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf00000000100000000000100200300000100200300000000100000000000100200000000000000100200300400000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 215, 218, 219, 220, 222, 223, 227, 231, 232, 233, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 215, 218, 219, 220, 222, 223, 227, 231, 232, 233, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 6750 (start 21) gridRef16x841 := runRef16x841

theorem grid : Lift.gate 238 17 21 frame split 73090
    (Carrier.stop 238 schedule gridRef16x841) = true := by decide +kernel

theorem entered : Lift.Entry rule 73090 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,43,47⟩ 237 21 73090
    (Carrier.stop 238 schedule gridRef16x841) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73090 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73090 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 215, 218, 219, 220, 222, 223, 227, 231, 232, 233, 235, 236]

theorem transferred : RawEntry witness split 73090 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73090 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73090 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73090) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73090+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73090) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73090 frame ∧
      Highway (fun i => orbit v (73090+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x841
