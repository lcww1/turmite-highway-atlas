import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x345 232 0xe00000100000000100200300400500000100200000100200300000100200300000100200000000000000000000100200300000000000100000000100200000000000000100000100200300400500600700000000100000100000100200000000000000000100000100000100200000000000100000000000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 18585
#last_grid gridRef15x345 runRef15x345

namespace Ref15x345
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 153, 154, 156, 157, 158, 161, 163, 165, 166, 167, 168, 169, 172, 174, 176, 177, 185, 187, 188, 189, 190, 193, 194, 196, 197, 198, 202, 203, 204, 205, 206, 207, 210, 214, 218, 221, 227, 228, 230]
def split : Second.Split 13 := ⟨8,11,4,2,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xe00000100000000100200300400500000100200000100200300000100200300000100200000000000000000000100200300000000000100000000100200000000000000100000100200300400500600700000000100000100000100200000000000000000100000100000100200000000000100000000000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 153, 154, 156, 157, 158, 161, 163, 165, 166, 167, 168, 169, 172, 174, 176, 177, 185, 187, 188, 189, 190, 193, 194, 196, 197, 198, 202, 203, 204, 205, 206, 207, 210, 214, 218, 221, 227, 228, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 153, 154, 156, 157, 158, 161, 163, 165, 166, 167, 168, 169, 172, 174, 176, 177, 185, 187, 188, 189, 190, 193, 194, 196, 197, 198, 202, 203, 204, 205, 206, 207, 210, 214, 218, 221, 227, 228, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 18585 (start 16) gridRef15x345 := runRef15x345

theorem grid : Lift.gate 232 24 16 frame split 123263
    (Carrier.stop 232 schedule gridRef15x345) = true := by decide +kernel

theorem entered : Lift.Entry rule 123263 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-27,46,54⟩ 231 16 123263
    (Carrier.stop 232 schedule gridRef15x345) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 123263 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 123263 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 153, 154, 156, 157, 158, 161, 163, 165, 166, 167, 168, 169, 172, 174, 176, 177, 185, 187, 188, 189, 190, 193, 194, 196, 197, 198, 202, 203, 204, 205, 206, 207, 210, 214, 218, 221, 227, 228, 230]

theorem transferred : RawEntry witness split 123263 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 123263 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 123263 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=123263) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (123263+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=123263) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 123263 frame ∧
      Highway (fun i => orbit v (123263+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x345
