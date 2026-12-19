import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x583 214 0xf01001101201301400000000100200300000000000100000000000100200300000100000000100000000100000000100000100000100000000100000100000100200300000100000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 3076
#last_grid gridRef16x583 runRef16x583

namespace Ref16x583
def rule := Lift.literal 213 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 172, 174, 176, 177, 179, 181, 183, 184, 186, 187, 189, 190, 192, 196, 197, 198, 200, 201, 202, 206, 207]
def split : Second.Split 14 := ⟨9,0,1,2,12,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf01001101201301400000000100200300000000000100000000000100200300000100000000100000000100000000100000100000100000000100000100000100200300000100000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 172, 174, 176, 177, 179, 181, 183, 184, 186, 187, 189, 190, 192, 196, 197, 198, 200, 201, 202, 206, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=213) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 172, 174, 176, 177, 179, 181, 183, 184, 186, 187, 189, 190, 192, 196, 197, 198, 200, 201, 202, 206, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 3076 (start 11) gridRef16x583 := runRef16x583

theorem grid : Lift.gate 214 20 11 frame split 34122
    (Carrier.stop 214 schedule gridRef16x583) = true := by decide +kernel

theorem entered : Lift.Entry rule 34122 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,30,29⟩ 213 11 34122
    (Carrier.stop 214 schedule gridRef16x583) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34122 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34122 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 172, 174, 176, 177, 179, 181, 183, 184, 186, 187, 189, 190, 192, 196, 197, 198, 200, 201, 202, 206, 207]

theorem transferred : RawEntry witness split 34122 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34122 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34122 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34122) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34122+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34122) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34122 frame ∧
      Highway (fun i => orbit v (34122+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x583
