import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x125 163 0xe00f01001101201301400000000000000000000100000100200000100200300400500000100200000100200300000000100000000000100200300000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 3549
#last_grid gridRef15x125 runRef15x125

namespace Ref15x125
def rule := Lift.literal 162 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 148, 150, 151, 152, 153, 154, 155]
def split : Second.Split 13 := ⟨10,3,0,0,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xe00f01001101201301400000000000000000000100000100200000100200300400500000100200000100200300000000100000000000100200300000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 148, 150, 151, 152, 153, 154, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 148, 150, 151, 152, 153, 154, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 3549 (start 23) gridRef15x125 := runRef15x125

theorem grid : Lift.gate 163 19 23 frame split 30791
    (Carrier.stop 163 schedule gridRef15x125) = true := by decide +kernel

theorem entered : Lift.Entry rule 30791 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-12,31,27⟩ 162 23 30791
    (Carrier.stop 163 schedule gridRef15x125) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30791 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30791 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 148, 150, 151, 152, 153, 154, 155]

theorem transferred : RawEntry witness split 30791 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30791 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30791 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30791) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30791+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30791) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30791 frame ∧
      Highway (fun i => orbit v (30791+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x125
