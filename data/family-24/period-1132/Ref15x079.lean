import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x079 201 0xe00000000100200000000000000100000000100200300000100000000000100200000000000100000100000100000100000000100200000000000100200000100000000100200300400000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 6544
#last_grid gridRef15x079 runRef15x079

namespace Ref15x079
def rule := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 156, 157, 159, 162, 163, 164, 167, 168, 170, 172, 174, 176, 177, 178, 181, 182, 183, 185, 189, 190, 192, 193, 194, 195, 198, 199]
def split : Second.Split 13 := ⟨0,5,9,10,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00000000100200000000000000100000000100200300000100000000000100200000000000100000100000100000100000000100200000000000100200000100000000100200300400000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 156, 157, 159, 162, 163, 164, 167, 168, 170, 172, 174, 176, 177, 178, 181, 182, 183, 185, 189, 190, 192, 193, 194, 195, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 156, 157, 159, 162, 163, 164, 167, 168, 170, 172, 174, 176, 177, 178, 181, 182, 183, 185, 189, 190, 192, 193, 194, 195, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 6544 (start 13) gridRef15x079 := runRef15x079

theorem grid : Lift.gate 201 16 13 frame split 50701
    (Carrier.stop 201 schedule gridRef15x079) = true := by decide +kernel

theorem entered : Lift.Entry rule 50701 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-20,37,35⟩ 200 13 50701
    (Carrier.stop 201 schedule gridRef15x079) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50701 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50701 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 156, 157, 159, 162, 163, 164, 167, 168, 170, 172, 174, 176, 177, 178, 181, 182, 183, 185, 189, 190, 192, 193, 194, 195, 198, 199]

theorem transferred : RawEntry witness split 50701 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50701 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50701 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50701) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50701+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50701) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50701 frame ∧
      Highway (fun i => orbit v (50701+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x079
