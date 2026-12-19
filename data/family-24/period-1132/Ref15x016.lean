import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x016 231 0xe00f01000000100000000100000100000100000100200000100000000000100200000100000100000000100000000100200300400000100000000000000000000100000000100200000100000000100200000000100000000000000100200300000000000000100200000100000100200300400000100000100200300400500600000000000000000100000100200000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10017
#last_grid gridRef15x016 runRef15x016

namespace Ref15x016
def rule := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 144, 151, 153, 158, 160, 163, 164, 165, 166, 170, 171, 172, 173, 175, 176, 179, 180, 182, 185, 186, 188, 189, 190, 191, 192, 193, 195, 200, 201, 203, 204, 206, 208, 211, 212, 213, 215, 218, 220, 222, 224, 225, 227]
def split : Second.Split 13 := ⟨0,1,2,10,10,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f01000000100000000100000100000100000100200000100000000000100200000100000100000000100000000100200300400000100000000000000000000100000000100200000100000000100200000000100000000000000100200300000000000000100200000100000100200300400000100000100200300400500600000000000000000100000100200000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 144, 151, 153, 158, 160, 163, 164, 165, 166, 170, 171, 172, 173, 175, 176, 179, 180, 182, 185, 186, 188, 189, 190, 191, 192, 193, 195, 200, 201, 203, 204, 206, 208, 211, 212, 213, 215, 218, 220, 222, 224, 225, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 144, 151, 153, 158, 160, 163, 164, 165, 166, 170, 171, 172, 173, 175, 176, 179, 180, 182, 185, 186, 188, 189, 190, 191, 192, 193, 195, 200, 201, 203, 204, 206, 208, 211, 212, 213, 215, 218, 220, 222, 224, 225, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 10017 (start 17) gridRef15x016 := runRef15x016

theorem grid : Lift.gate 231 22 17 frame split 79447
    (Carrier.stop 231 schedule gridRef15x016) = true := by decide +kernel

theorem entered : Lift.Entry rule 79447 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,49,42⟩ 230 17 79447
    (Carrier.stop 231 schedule gridRef15x016) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79447 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79447 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 144, 151, 153, 158, 160, 163, 164, 165, 166, 170, 171, 172, 173, 175, 176, 179, 180, 182, 185, 186, 188, 189, 190, 191, 192, 193, 195, 200, 201, 203, 204, 206, 208, 211, 212, 213, 215, 218, 220, 222, 224, 225, 227]

theorem transferred : RawEntry witness split 79447 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79447 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79447 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79447) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79447+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79447) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79447 frame ∧
      Highway (fun i => orbit v (79447+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x016
