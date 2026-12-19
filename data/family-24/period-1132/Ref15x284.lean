import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x284 237 0xe00f01000000100000000000000100000100200000100000100000100200300400000000100000000100200000000000000000000000000100200000000000000100200000000000000000100000000100000100000100000100000100000100200300000000000100200300400500000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 16352
#last_grid gridRef15x284 runRef15x284

namespace Ref15x284
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 168, 169, 170, 174, 176, 178, 180, 182, 184, 185, 187, 188, 189, 190, 191, 194, 195, 196, 197, 200, 201, 202, 203, 204, 205, 206, 207, 210, 211, 213, 214, 219, 221, 223, 226, 228, 229, 230, 231, 233]
def split : Second.Split 13 := ⟨9,3,9,1,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-20),.south⟩
def schedule := 0xe00f01000000100000000000000100000100200000100000100000100200300400000000100000000100200000000000000000000000000100200000000000000100200000000000000000100000000100000100000100000100000100000100200300000000000100200300400500000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 168, 169, 170, 174, 176, 178, 180, 182, 184, 185, 187, 188, 189, 190, 191, 194, 195, 196, 197, 200, 201, 202, 203, 204, 205, 206, 207, 210, 211, 213, 214, 219, 221, 223, 226, 228, 229, 230, 231, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 168, 169, 170, 174, 176, 178, 180, 182, 184, 185, 187, 188, 189, 190, 191, 194, 195, 196, 197, 200, 201, 202, 203, 204, 205, 206, 207, 210, 211, 213, 214, 219, 221, 223, 226, 228, 229, 230, 231, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 16352 (start 21) gridRef15x284 := runRef15x284

theorem grid : Lift.gate 237 13 21 frame split 92145
    (Carrier.stop 237 schedule gridRef15x284) = true := by decide +kernel

theorem entered : Lift.Entry rule 92145 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,47,37⟩ 236 21 92145
    (Carrier.stop 237 schedule gridRef15x284) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 92145 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 92145 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 168, 169, 170, 174, 176, 178, 180, 182, 184, 185, 187, 188, 189, 190, 191, 194, 195, 196, 197, 200, 201, 202, 203, 204, 205, 206, 207, 210, 211, 213, 214, 219, 221, 223, 226, 228, 229, 230, 231, 233]

theorem transferred : RawEntry witness split 92145 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 92145 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 92145 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=92145) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (92145+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=92145) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 92145 frame ∧
      Highway (fun i => orbit v (92145+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x284
