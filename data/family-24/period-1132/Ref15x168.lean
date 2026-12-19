import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x168 186 0xe00f01000000000000000100000000100200300400000000100000100200000000100200000100000000000100200000000000000100200000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 5457
#last_grid gridRef15x168 runRef15x168

namespace Ref15x168
def rule := Lift.literal 185 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 154, 157, 158, 159, 161, 164, 165, 168, 170, 171, 176, 177, 179, 180, 181, 182]
def split : Second.Split 13 := ⟨9,11,13,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01000000000000000100000000100200300400000000100000100200000000100200000100000000000100200000000000000100200000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 154, 157, 158, 159, 161, 164, 165, 168, 170, 171, 176, 177, 179, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 154, 157, 158, 159, 161, 164, 165, 168, 170, 171, 176, 177, 179, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 5457 (start 15) gridRef15x168 := runRef15x168

theorem grid : Lift.gate 186 16 15 frame split 56439
    (Carrier.stop 186 schedule gridRef15x168) = true := by decide +kernel

theorem entered : Lift.Entry rule 56439 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-21,44,36⟩ 185 15 56439
    (Carrier.stop 186 schedule gridRef15x168) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56439 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56439 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 154, 157, 158, 159, 161, 164, 165, 168, 170, 171, 176, 177, 179, 180, 181, 182]

theorem transferred : RawEntry witness split 56439 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56439 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56439 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56439) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56439+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56439) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56439 frame ∧
      Highway (fun i => orbit v (56439+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x168
