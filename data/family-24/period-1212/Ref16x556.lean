import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x556 225 0xf01001101200000100000100200300000000000000100200000000100200300400500000000100000000000000000100000100200300000100200000100000100200300000100200000000100200300000100200300000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 10407
#last_grid gridRef16x556 runRef16x556

namespace Ref16x556
def rule := Lift.literal 224 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 179, 183, 185, 188, 192, 194, 195, 196, 197, 198, 200, 201, 207, 208, 211, 212, 213, 214, 218, 220]
def split : Second.Split 14 := ⟨2,11,1,9,1,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xf01001101200000100000100200300000000000000100200000000100200300400500000000100000000000000000100000100200300000100200000100000100200300000100200000000100200300000100200300000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 179, 183, 185, 188, 192, 194, 195, 196, 197, 198, 200, 201, 207, 208, 211, 212, 213, 214, 218, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=224) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 179, 183, 185, 188, 192, 194, 195, 196, 197, 198, 200, 201, 207, 208, 211, 212, 213, 214, 218, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 10407 (start 30) gridRef16x556 := runRef16x556

theorem grid : Lift.gate 225 13 30 frame split 79147
    (Carrier.stop 225 schedule gridRef16x556) = true := by decide +kernel

theorem entered : Lift.Entry rule 79147 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-16,42,41⟩ 224 30 79147
    (Carrier.stop 225 schedule gridRef16x556) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79147 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79147 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 179, 183, 185, 188, 192, 194, 195, 196, 197, 198, 200, 201, 207, 208, 211, 212, 213, 214, 218, 220]

theorem transferred : RawEntry witness split 79147 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79147 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79147 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79147) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79147+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79147) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79147 frame ∧
      Highway (fun i => orbit v (79147+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x556
