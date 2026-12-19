import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x340 200 0xe00000000100000100000100200000100000000000100200300400000000100200300400500000100200000100000100200000100000000100000000100000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 5907
#last_grid gridRef15x340 runRef15x340

namespace Ref15x340
def rule := Lift.literal 199 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 186, 187, 188, 190, 193, 195, 197, 198]
def split : Second.Split 13 := ⟨2,0,4,8,11,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000100000100000100200000100000000000100200300400000000100200300400500000100200000100000100200000100000000100000000100000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 186, 187, 188, 190, 193, 195, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=199) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 186, 187, 188, 190, 193, 195, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 5907 (start 16) gridRef15x340 := runRef15x340

theorem grid : Lift.gate 200 13 16 frame split 45383
    (Carrier.stop 200 schedule gridRef15x340) = true := by decide +kernel

theorem entered : Lift.Entry rule 45383 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,34,33⟩ 199 16 45383
    (Carrier.stop 200 schedule gridRef15x340) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45383 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45383 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 186, 187, 188, 190, 193, 195, 197, 198]

theorem transferred : RawEntry witness split 45383 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45383 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45383 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45383) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45383+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45383) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45383 frame ∧
      Highway (fun i => orbit v (45383+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x340
