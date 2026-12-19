import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x176 209 0x1001101200000000000100000000100200300000100200300000100200000100000000000000000100200300000100000000100000100200300000000000000100200300400000100000100200000100000000100200300400000000100200000000100200300000100200000000100200300000100200300000100000000100200300400500000000100200000000100200000000100000000000100200000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 3852
#last_grid gridRef17x176 runRef17x176

namespace Ref17x176
def rule := Lift.literal 208 [15, 32, 49, 66, 83, 99, 100, 102, 103, 106, 107, 108, 110, 111, 114, 115, 118, 119, 125, 126, 128, 132, 136, 137, 140, 144, 145, 148, 149, 154, 155, 157, 160, 162, 167, 168, 169, 170, 174, 176, 177, 179, 183, 184, 185, 186, 187, 189, 192, 196, 200, 201, 203, 204, 205]
def split : Second.Split 15 := ⟨0,11,0,12,2,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,11),.north⟩
def schedule := 0x1001101200000000000100000000100200300000100200300000100200000100000000000000000100200300000100000000100000100200300000000000000100200300400000100000100200000100000000100200300400000000100200000000100200300000100200000000100200300000100200300000100000000100200300400500000000100200000000100200000000100000000000100200000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 106, 107, 108, 110, 111, 114, 115, 118, 119, 125, 126, 128, 132, 136, 137, 140, 144, 145, 148, 149, 154, 155, 157, 160, 162, 167, 168, 169, 170, 174, 176, 177, 179, 183, 184, 185, 186, 187, 189, 192, 196, 200, 201, 203, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=208) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 106, 107, 108, 110, 111, 114, 115, 118, 119, 125, 126, 128, 132, 136, 137, 140, 144, 145, 148, 149, 154, 155, 157, 160, 162, 167, 168, 169, 170, 174, 176, 177, 179, 183, 184, 185, 186, 187, 189, 192, 196, 200, 201, 203, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 3852 (start 19) gridRef17x176 := runRef17x176

theorem grid : Lift.gate 209 14 19 frame split 39179
    (Carrier.stop 209 schedule gridRef17x176) = true := by decide +kernel

theorem entered : Lift.Entry rule 39179 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-11,35,25⟩ 208 19 39179
    (Carrier.stop 209 schedule gridRef17x176) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39179 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39179 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [15, 32, 49, 66, 83, 99, 100, 102, 103, 106, 107, 108, 110, 111, 114, 115, 118, 119, 125, 126, 128, 132, 136, 137, 140, 144, 145, 148, 149, 154, 155, 157, 160, 162, 167, 168, 169, 170, 174, 176, 177, 179, 183, 184, 185, 186, 187, 189, 192, 196, 200, 201, 203, 204, 205]

theorem transferred : RawEntry witness split 39179 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39179 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39179 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39179) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39179+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39179) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39179 frame ∧
      Highway (fun i => orbit v (39179+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x176
