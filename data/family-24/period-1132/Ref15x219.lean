import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x219 206 0xe00f01001101201300000100200000100000000100000100000000000100000100000000000000000100200300400000100200000100000000000000100200000000100000000000100000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10828
#last_grid gridRef15x219 runRef15x219

namespace Ref15x219
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 160, 162, 163, 166, 167, 168, 169, 171, 174, 179, 180, 181, 182, 183, 185, 187, 188, 189, 191, 193, 194, 196, 199]
def split : Second.Split 13 := ⟨1,3,9,9,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00f01001101201300000100200000100000000100000100000000000100000100000000000000000100200300400000100200000100000000000000100200000000100000000000100000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 160, 162, 163, 166, 167, 168, 169, 171, 174, 179, 180, 181, 182, 183, 185, 187, 188, 189, 191, 193, 194, 196, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 160, 162, 163, 166, 167, 168, 169, 171, 174, 179, 180, 181, 182, 183, 185, 187, 188, 189, 191, 193, 194, 196, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 10828 (start 17) gridRef15x219 := runRef15x219

theorem grid : Lift.gate 206 15 17 frame split 80037
    (Carrier.stop 206 schedule gridRef15x219) = true := by decide +kernel

theorem entered : Lift.Entry rule 80037 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,42,42⟩ 205 17 80037
    (Carrier.stop 206 schedule gridRef15x219) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80037 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80037 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 158, 159, 160, 162, 163, 166, 167, 168, 169, 171, 174, 179, 180, 181, 182, 183, 185, 187, 188, 189, 191, 193, 194, 196, 199]

theorem transferred : RawEntry witness split 80037 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80037 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80037 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80037) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80037+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80037) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80037 frame ∧
      Highway (fun i => orbit v (80037+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x219
