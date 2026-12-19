import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1342 208 0x1001101200000100000000100200300400500600000000000100200000000000000000000100000100200000100000000100000100200300000000000100200300400500600700000000000100200000000000000100000000000100200000000100200000100000000100200300000100200000100200300400500000100200300400500600000100000000000100200000100200000000000000100200000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 7306
#last_grid gridRef17x1342 runRef17x1342

namespace Ref17x1342
def rule := Lift.literal 207 [15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 168, 169, 170, 174, 176, 177, 179, 182, 184, 185, 186, 187, 188, 189, 192, 193, 194, 201, 202, 204]
def split : Second.Split 15 := ⟨7,0,1,5,13,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001101200000100000000100200300400500600000000000100200000000000000000000100000100200000100000000100000100200300000000000100200300400500600700000000000100200000000000000100000000000100200000000100200000100000000100200300000100200000100200300400500000100200300400500600000100000000000100200000100200000000000000100200000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 168, 169, 170, 174, 176, 177, 179, 182, 184, 185, 186, 187, 188, 189, 192, 193, 194, 201, 202, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=207) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 168, 169, 170, 174, 176, 177, 179, 182, 184, 185, 186, 187, 188, 189, 192, 193, 194, 201, 202, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 7306 (start 21) gridRef17x1342 := runRef17x1342

theorem grid : Lift.gate 208 13 21 frame split 89945
    (Carrier.stop 208 schedule gridRef17x1342) = true := by decide +kernel

theorem entered : Lift.Entry rule 89945 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,54,40⟩ 207 21 89945
    (Carrier.stop 208 schedule gridRef17x1342) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89945 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89945 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 168, 169, 170, 174, 176, 177, 179, 182, 184, 185, 186, 187, 188, 189, 192, 193, 194, 201, 202, 204]

theorem transferred : RawEntry witness split 89945 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89945 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89945 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=89945) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89945+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=89945) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89945 frame ∧
      Highway (fun i => orbit v (89945+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1342
