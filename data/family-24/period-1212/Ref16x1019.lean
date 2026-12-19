import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1019 235 0xf01000000000100000000100200000000000100000000100200000100200000100200300400000100000100000100000000100000100000000000100000000000100200300000100000000000000100200300000000000000000000000100000000000000000000000000100200300000000100200000000100200300000100000100000000000100200000100200300400500000100200000100200000000100200300400000000100000100200000000100200300000100200000000100000000100000100200000000000000000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 6604
#last_grid gridRef16x1019 runRef16x1019

namespace Ref16x1019
def rule := Lift.literal 234 [14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 205, 207, 209, 214, 217, 220, 221, 223, 224, 225, 228, 229, 231, 232]
def split : Second.Split 14 := ⟨6,10,0,5,2,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf01000000000100000000100200000000000100000000100200000100200000100200300400000100000100000100000000100000100000000000100000000000100200300000100000000000000100200300000000000000000000000100000000000000000000000000100200300000000100200000000100200300000100000100000000000100200000100200300400500000100200000100200000000100200300400000000100000100200000000100200300000100200000000100000000100000100200000000000000000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 205, 207, 209, 214, 217, 220, 221, 223, 224, 225, 228, 229, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=234) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 205, 207, 209, 214, 217, 220, 221, 223, 224, 225, 228, 229, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 6604 (start 20) gridRef16x1019 := runRef16x1019

theorem grid : Lift.gate 235 13 20 frame split 52981
    (Carrier.stop 235 schedule gridRef16x1019) = true := by decide +kernel

theorem entered : Lift.Entry rule 52981 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,43,33⟩ 234 20 52981
    (Carrier.stop 235 schedule gridRef16x1019) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52981 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52981 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 205, 207, 209, 214, 217, 220, 221, 223, 224, 225, 228, 229, 231, 232]

theorem transferred : RawEntry witness split 52981 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52981 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52981 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=52981) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52981+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=52981) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52981 frame ∧
      Highway (fun i => orbit v (52981+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1019
