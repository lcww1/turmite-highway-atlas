import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x695 199 0xe00000100000100000100000100000000000100000100200000100200000000100000000000100000000000100000100000100200300000100200300400000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 7178
#last_grid gridRef15x695 runRef15x695

namespace Ref15x695
def rule := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 162, 166, 168, 170, 171, 172, 174, 175, 176, 178, 179, 182, 185, 187, 188, 189, 191, 193, 195, 197]
def split : Second.Split 13 := ⟨4,1,9,6,10,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00000100000100000100000100000000000100000100200000100200000000100000000000100000000000100000100000100200300000100200300400000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 162, 166, 168, 170, 171, 172, 174, 175, 176, 178, 179, 182, 185, 187, 188, 189, 191, 193, 195, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 162, 166, 168, 170, 171, 172, 174, 175, 176, 178, 179, 182, 185, 187, 188, 189, 191, 193, 195, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 7178 (start 14) gridRef15x695 := runRef15x695

theorem grid : Lift.gate 199 13 14 frame split 54505
    (Carrier.stop 199 schedule gridRef15x695) = true := by decide +kernel

theorem entered : Lift.Entry rule 54505 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-19,33,37⟩ 198 14 54505
    (Carrier.stop 199 schedule gridRef15x695) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54505 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54505 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 162, 166, 168, 170, 171, 172, 174, 175, 176, 178, 179, 182, 185, 187, 188, 189, 191, 193, 195, 197]

theorem transferred : RawEntry witness split 54505 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54505 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54505 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54505) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54505+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=54505) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54505 frame ∧
      Highway (fun i => orbit v (54505+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x695
