import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x139 211 0xe00f00000000000000100200000000000100000100200000000000100200300400000100200000000000100000000000000000100200300000100200300400500600000000000100000100200000000000100200000000000000100000100000100200300400500600700800900a00000100000100000000100200300000100000000100000100000000100200000000100000100200300000100000000000100000000100200300400500600000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 32 "" 16384 9247
#last_grid gridRef15x139 runRef15x139

namespace Ref15x139
def rule := Lift.literal 210 [13, 28, 43, 58, 73, 88, 89, 90, 92, 93, 95, 102, 103, 105, 106, 107, 109, 113, 115, 116, 119, 120, 122, 124, 125, 127, 131, 132, 134, 136, 147, 149, 151, 152, 153, 154, 157, 158, 159, 162, 164, 165, 166, 173, 177, 178, 179, 180, 181, 183, 184, 185, 188, 193, 194, 195, 198, 200, 201, 202, 205, 206, 207, 208]
def split : Second.Split 13 := ⟨0,9,13,10,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-9),.south⟩
def schedule := 0xe00f00000000000000100200000000000100000100200000000000100200300400000100200000000000100000000000000000100200300000100200300400500600000000000100000100200000000000100200000000000000100000100000100200300400500600700800900a00000100000100000000100200300000100000000100000100000000100200000000100000100200300000100000000000100000000100200300400500600000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 92, 93, 95, 102, 103, 105, 106, 107, 109, 113, 115, 116, 119, 120, 122, 124, 125, 127, 131, 132, 134, 136, 147, 149, 151, 152, 153, 154, 157, 158, 159, 162, 164, 165, 166, 173, 177, 178, 179, 180, 181, 183, 184, 185, 188, 193, 194, 195, 198, 200, 201, 202, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=210) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 92, 93, 95, 102, 103, 105, 106, 107, 109, 113, 115, 116, 119, 120, 122, 124, 125, 127, 131, 132, 134, 136, 147, 149, 151, 152, 153, 154, 157, 158, 159, 162, 164, 165, 166, 173, 177, 178, 179, 180, 181, 183, 184, 185, 188, 193, 194, 195, 198, 200, 201, 202, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 9247 (start 32) gridRef15x139 := runRef15x139

theorem grid : Lift.gate 211 13 32 frame split 75051
    (Carrier.stop 211 schedule gridRef15x139) = true := by decide +kernel

theorem entered : Lift.Entry rule 75051 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-10,39,37⟩ 210 32 75051
    (Carrier.stop 211 schedule gridRef15x139) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75051 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75051 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [13, 28, 43, 58, 73, 88, 89, 90, 92, 93, 95, 102, 103, 105, 106, 107, 109, 113, 115, 116, 119, 120, 122, 124, 125, 127, 131, 132, 134, 136, 147, 149, 151, 152, 153, 154, 157, 158, 159, 162, 164, 165, 166, 173, 177, 178, 179, 180, 181, 183, 184, 185, 188, 193, 194, 195, 198, 200, 201, 202, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 75051 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75051 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75051 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75051) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75051+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75051) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75051 frame ∧
      Highway (fun i => orbit v (75051+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x139
