import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x014 186 0xe00f01001101201301400000000000000000000000000100000100200300400500000000000000000000000100000000000100200000000100200000000100000100200300400000000100000100200000000100200300400500600700800900a00000100000100200300000100200300000000100000000100200300400000000000000100200300400500000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 5415
#last_grid gridRef15x014 runRef15x014

namespace Ref15x014
def rule := Lift.literal 185 [13, 28, 43, 58, 73, 88, 91, 92, 98, 99, 100, 101, 106, 107, 109, 110, 114, 118, 120, 131, 132, 135, 137, 138, 143, 145, 146, 149, 150, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 169, 171, 172, 173, 174, 175, 176, 177, 178]
def split : Second.Split 13 := ⟨0,1,0,10,10,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xe00f01001101201301400000000000000000000000000100000100200300400500000000000000000000000100000000000100200000000100200000000100000100200300400000000100000100200000000100200300400500600700800900a00000100000100200300000100200300000000100000000100200300400000000000000100200300400500000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 98, 99, 100, 101, 106, 107, 109, 110, 114, 118, 120, 131, 132, 135, 137, 138, 143, 145, 146, 149, 150, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 169, 171, 172, 173, 174, 175, 176, 177, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=185) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 98, 99, 100, 101, 106, 107, 109, 110, 114, 118, 120, 131, 132, 135, 137, 138, 143, 145, 146, 149, 150, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 169, 171, 172, 173, 174, 175, 176, 177, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 5415 (start 24) gridRef15x014 := runRef15x014

theorem grid : Lift.gate 186 15 24 frame split 56886
    (Carrier.stop 186 schedule gridRef15x014) = true := by decide +kernel

theorem entered : Lift.Entry rule 56886 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,35,40⟩ 185 24 56886
    (Carrier.stop 186 schedule gridRef15x014) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56886 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56886 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [13, 28, 43, 58, 73, 88, 91, 92, 98, 99, 100, 101, 106, 107, 109, 110, 114, 118, 120, 131, 132, 135, 137, 138, 143, 145, 146, 149, 150, 153, 154, 155, 157, 158, 159, 160, 161, 162, 163, 169, 171, 172, 173, 174, 175, 176, 177, 178]

theorem transferred : RawEntry witness split 56886 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56886 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56886 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56886) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56886+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56886) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56886 frame ∧
      Highway (fun i => orbit v (56886+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x014
