import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1036 226 0xf01001100000100200300000000100000100000000100200300400000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 7266
#last_grid gridRef16x1036 runRef16x1036

namespace Ref16x1036
def rule := Lift.literal 225 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 215, 217, 218, 222]
def split : Second.Split 14 := ⟨5,4,1,6,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf01001100000100200300000000100000100000000100200300400000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 215, 217, 218, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=225) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 215, 217, 218, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 7266 (start 21) gridRef16x1036 := runRef16x1036

theorem grid : Lift.gate 226 17 21 frame split 77734
    (Carrier.stop 226 schedule gridRef16x1036) = true := by decide +kernel

theorem entered : Lift.Entry rule 77734 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,43,47⟩ 225 21 77734
    (Carrier.stop 226 schedule gridRef16x1036) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77734 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77734 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 215, 217, 218, 222]

theorem transferred : RawEntry witness split 77734 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77734 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77734 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77734) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77734+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77734) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77734 frame ∧
      Highway (fun i => orbit v (77734+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1036
