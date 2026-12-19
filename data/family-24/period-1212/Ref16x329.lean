import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x329 210 0xf01001101201301401500000100000100000000000100000000100000100000100200300400500000100200000000100000000100000100000000000000000100200300000100000100000000000100200000000100000000100000100000100200000000000000100000000100000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 5494
#last_grid gridRef16x329 runRef16x329

namespace Ref16x329
def rule := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 143, 144, 147, 149, 151, 152, 154, 155, 158, 159, 160, 162, 164, 168, 169, 170, 171, 172, 174, 176, 177, 179, 180, 183, 189, 191, 193, 194, 196, 197, 198, 200, 202]
def split : Second.Split 14 := ⟨1,8,14,10,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01001101201301401500000100000100000000000100000000100000100000100200300400500000100200000000100000000100000100000000000000000100200300000100000100000000000100200000000100000000100000100000100200000000000000100000000100000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 143, 144, 147, 149, 151, 152, 154, 155, 158, 159, 160, 162, 164, 168, 169, 170, 171, 172, 174, 176, 177, 179, 180, 183, 189, 191, 193, 194, 196, 197, 198, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 143, 144, 147, 149, 151, 152, 154, 155, 158, 159, 160, 162, 164, 168, 169, 170, 171, 172, 174, 176, 177, 179, 180, 183, 189, 191, 193, 194, 196, 197, 198, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 5494 (start 26) gridRef16x329 := runRef16x329

theorem grid : Lift.gate 210 20 26 frame split 43121
    (Carrier.stop 210 schedule gridRef16x329) = true := by decide +kernel

theorem entered : Lift.Entry rule 43121 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-14,39,29⟩ 209 26 43121
    (Carrier.stop 210 schedule gridRef16x329) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43121 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43121 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 143, 144, 147, 149, 151, 152, 154, 155, 158, 159, 160, 162, 164, 168, 169, 170, 171, 172, 174, 176, 177, 179, 180, 183, 189, 191, 193, 194, 196, 197, 198, 200, 202]

theorem transferred : RawEntry witness split 43121 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43121 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43121 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43121) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43121+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43121) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43121 frame ∧
      Highway (fun i => orbit v (43121+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x329
