import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x826 214 0xe00f01001101201300000100200000000100000000000100200300400500600700000100200300400000100200000000100000000100200300400000000100000000100200300000000000100200300000000000000100200300000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 14090
#last_grid gridRef15x826 runRef15x826

namespace Ref15x826
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 157, 158, 159, 160, 164, 165, 166, 170, 171, 173, 174, 179, 180, 182, 183, 186, 191, 199, 200, 201, 203, 204, 207]
def split : Second.Split 13 := ⟨4,11,0,6,0,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00f01001101201300000100200000000100000000000100200300400500600700000100200300400000100200000000100000000100200300400000000100000000100200300000000000100200300000000000000100200300000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 157, 158, 159, 160, 164, 165, 166, 170, 171, 173, 174, 179, 180, 182, 183, 186, 191, 199, 200, 201, 203, 204, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 157, 158, 159, 160, 164, 165, 166, 170, 171, 173, 174, 179, 180, 182, 183, 186, 191, 199, 200, 201, 203, 204, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 14090 (start 18) gridRef15x826 := runRef15x826

theorem grid : Lift.gate 214 13 18 frame split 98945
    (Carrier.stop 214 schedule gridRef15x826) = true := by decide +kernel

theorem entered : Lift.Entry rule 98945 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-19,43,44⟩ 213 18 98945
    (Carrier.stop 214 schedule gridRef15x826) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98945 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98945 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 157, 158, 159, 160, 164, 165, 166, 170, 171, 173, 174, 179, 180, 182, 183, 186, 191, 199, 200, 201, 203, 204, 207]

theorem transferred : RawEntry witness split 98945 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98945 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98945 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98945) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98945+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98945) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98945 frame ∧
      Highway (fun i => orbit v (98945+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x826
