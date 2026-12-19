import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x323 186 0xe00f01001101200000100200300000000000100000100200000000100000000000100000100000100200000000000000000100000000100200300400000100200300000000000100200000100200300000000100000000000100200300400000100000100200300400500000100000100200000000100000100000100200300000000100200300000000100200000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 5991
#last_grid gridRef15x323 runRef15x323

namespace Ref15x323
def rule := Lift.literal 185 [13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 99, 100, 104, 106, 108, 109, 112, 114, 120, 122, 127, 128, 129, 131, 132, 136, 139, 140, 141, 145, 150, 151, 153, 154, 155, 156, 157, 160, 162, 164, 165, 166, 168, 169, 172, 174, 175, 176, 180]
def split : Second.Split 13 := ⟨1,11,1,9,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,21),.west⟩
def schedule := 0xe00f01001101200000100200300000000000100000100200000000100000000000100000100000100200000000000000000100000000100200300400000100200300000000000100200000100200300000000100000000000100200300400000100000100200300400500000100000100200000000100000100000100200300000000100200300000000100200000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 99, 100, 104, 106, 108, 109, 112, 114, 120, 122, 127, 128, 129, 131, 132, 136, 139, 140, 141, 145, 150, 151, 153, 154, 155, 156, 157, 160, 162, 164, 165, 166, 168, 169, 172, 174, 175, 176, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 99, 100, 104, 106, 108, 109, 112, 114, 120, 122, 127, 128, 129, 131, 132, 136, 139, 140, 141, 145, 150, 151, 153, 154, 155, 156, 157, 160, 162, 164, 165, 166, 168, 169, 172, 174, 175, 176, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 5991 (start 21) gridRef15x323 := runRef15x323

theorem grid : Lift.gate 186 15 21 frame split 53438
    (Carrier.stop 186 schedule gridRef15x323) = true := by decide +kernel

theorem entered : Lift.Entry rule 53438 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,38,42⟩ 185 21 53438
    (Carrier.stop 186 schedule gridRef15x323) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53438 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53438 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 99, 100, 104, 106, 108, 109, 112, 114, 120, 122, 127, 128, 129, 131, 132, 136, 139, 140, 141, 145, 150, 151, 153, 154, 155, 156, 157, 160, 162, 164, 165, 166, 168, 169, 172, 174, 175, 176, 180]

theorem transferred : RawEntry witness split 53438 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53438 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53438 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53438) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53438+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53438) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53438 frame ∧
      Highway (fun i => orbit v (53438+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x323
