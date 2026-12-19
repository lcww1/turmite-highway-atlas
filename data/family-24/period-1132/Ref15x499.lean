import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x499 221 0xe00000000000100200300400000000000100200300000000000000000000100000000000000100000100200000000000000100200000100000000100000100000100200300000000100000000100000000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 11777
#last_grid gridRef15x499 runRef15x499

namespace Ref15x499
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 206, 210, 211, 212, 217, 218, 219]
def split : Second.Split 13 := ⟨8,0,4,2,11,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000000100200300400000000000100200300000000000000000000100000000000000100000100200000000000000100200000100000000100000100000100200300000000100000000100000000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 206, 210, 211, 212, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 206, 210, 211, 212, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 11777 (start 16) gridRef15x499 := runRef15x499

theorem grid : Lift.gate 221 14 16 frame split 79975
    (Carrier.stop 221 schedule gridRef15x499) = true := by decide +kernel

theorem entered : Lift.Entry rule 79975 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,38,41⟩ 220 16 79975
    (Carrier.stop 221 schedule gridRef15x499) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79975 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79975 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 206, 210, 211, 212, 217, 218, 219]

theorem transferred : RawEntry witness split 79975 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79975 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79975 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79975) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79975+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79975) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79975 frame ∧
      Highway (fun i => orbit v (79975+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x499
