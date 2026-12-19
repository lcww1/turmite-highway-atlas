import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x889 221 0x1001101200000100000000000100200300000100000100200000000100000000000000000100000000000100000000100000000000000000100000000100200300000000000000000000000100200300000100000100200000100000100000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 13509
#last_grid gridRef17x889 runRef17x889

namespace Ref17x889
def rule := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 167, 171, 172, 173, 174, 175, 176, 177, 181, 182, 184, 185, 186, 187, 188, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 203, 204, 207, 209, 213, 214, 215, 217]
def split : Second.Split 15 := ⟨9,0,6,3,13,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001101200000100000000000100200300000100000100200000000100000000000000000100000000000100000000100000000000000000100000000100200300000000000000000000000100200300000100000100200000100000100000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 167, 171, 172, 173, 174, 175, 176, 177, 181, 182, 184, 185, 186, 187, 188, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 203, 204, 207, 209, 213, 214, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 167, 171, 172, 173, 174, 175, 176, 177, 181, 182, 184, 185, 186, 187, 188, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 203, 204, 207, 209, 213, 214, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 13509 (start 21) gridRef17x889 := runRef17x889

theorem grid : Lift.gate 221 13 21 frame split 101615
    (Carrier.stop 221 schedule gridRef17x889) = true := by decide +kernel

theorem entered : Lift.Entry rule 101615 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,43,50⟩ 220 21 101615
    (Carrier.stop 221 schedule gridRef17x889) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101615 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101615 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 167, 171, 172, 173, 174, 175, 176, 177, 181, 182, 184, 185, 186, 187, 188, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 203, 204, 207, 209, 213, 214, 215, 217]

theorem transferred : RawEntry witness split 101615 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101615 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101615 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=101615) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101615+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=101615) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101615 frame ∧
      Highway (fun i => orbit v (101615+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x889
