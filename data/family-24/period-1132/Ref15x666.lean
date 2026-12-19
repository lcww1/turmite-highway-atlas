import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x666 231 0xe00000100000000100200000100000000100200000100200000100000000000100200300400000100200300400500600700000100000000100200300000000100200300000100000000100000000000100200300400500000000000000000100200300000100000100200300000000100200300400500600000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 18568
#last_grid gridRef15x666 runRef15x666

namespace Ref15x666
def rule := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 185, 189, 190, 194, 195, 197, 205, 210, 211, 212, 214, 217, 220, 221, 223, 226, 227, 229]
def split : Second.Split 13 := ⟨3,11,8,7,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00000100000000100200000100000000100200000100200000100000000000100200300400000100200300400500600700000100000000100200300000000100200300000100000000100000000000100200300400500000000000000000100200300000100000100200300000000100200300400500600000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 185, 189, 190, 194, 195, 197, 205, 210, 211, 212, 214, 217, 220, 221, 223, 226, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 185, 189, 190, 194, 195, 197, 205, 210, 211, 212, 214, 217, 220, 221, 223, 226, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 18568 (start 20) gridRef15x666 := runRef15x666

theorem grid : Lift.gate 231 15 20 frame split 131437
    (Carrier.stop 231 schedule gridRef15x666) = true := by decide +kernel

theorem entered : Lift.Entry rule 131437 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,56,49⟩ 230 20 131437
    (Carrier.stop 231 schedule gridRef15x666) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 131437 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 131437 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 185, 189, 190, 194, 195, 197, 205, 210, 211, 212, 214, 217, 220, 221, 223, 226, 227, 229]

theorem transferred : RawEntry witness split 131437 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 131437 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 131437 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=131437) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (131437+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=131437) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 131437 frame ∧
      Highway (fun i => orbit v (131437+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x666
