import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x849 227 0xe00000000000000100000000100200300000000000100000000000000000000100200000000000000000100000100000000000100200000000100000100000100200000100200300000100200300400500600700000000000000000100000100000000100200000100200000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 28 "" 16384 13097
#last_grid gridRef15x849 runRef15x849

namespace Ref15x849
def rule := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 158, 161, 162, 164, 166, 167, 168, 169, 170, 178, 182, 185, 187, 189, 190, 193, 194, 195, 197, 199, 200, 201, 202, 203, 206, 207, 208, 209, 210, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]
def split : Second.Split 13 := ⟨5,11,4,5,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000000000100000000100200300000000000100000000000000000000100200000000000000000100000100000000000100200000000100000100000100200000100200300000100200300400500600700000000000000000100000100000000100200000100200000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 158, 161, 162, 164, 166, 167, 168, 169, 170, 178, 182, 185, 187, 189, 190, 193, 194, 195, 197, 199, 200, 201, 202, 203, 206, 207, 208, 209, 210, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 158, 161, 162, 164, 166, 167, 168, 169, 170, 178, 182, 185, 187, 189, 190, 193, 194, 195, 197, 199, 200, 201, 202, 203, 206, 207, 208, 209, 210, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 13097 (start 28) gridRef15x849 := runRef15x849

theorem grid : Lift.gate 227 15 28 frame split 91507
    (Carrier.stop 227 schedule gridRef15x849) = true := by decide +kernel

theorem entered : Lift.Entry rule 91507 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-20,52,40⟩ 226 28 91507
    (Carrier.stop 227 schedule gridRef15x849) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91507 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91507 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 158, 161, 162, 164, 166, 167, 168, 169, 170, 178, 182, 185, 187, 189, 190, 193, 194, 195, 197, 199, 200, 201, 202, 203, 206, 207, 208, 209, 210, 211, 213, 214, 215, 219, 220, 222, 223, 224, 225]

theorem transferred : RawEntry witness split 91507 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91507 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91507 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=91507) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91507+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=91507) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91507 frame ∧
      Highway (fun i => orbit v (91507+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x849
