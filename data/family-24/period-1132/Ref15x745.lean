import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x745 241 0xe00f01001100000100000000100000000100200300000100200300400500000000100000100000000100200300000000000000000000100000000000100000100200000000100000100000000000000100200000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 16585
#last_grid gridRef15x745 runRef15x745

namespace Ref15x745
def rule := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 214, 215, 217, 219, 220, 226, 230, 231, 233, 234, 236]
def split : Second.Split 13 := ⟨6,6,10,4,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f01001100000100000000100000000100200300000100200300400500000000100000100000000100200300000000000000000000100000000000100000100200000000100000100000000000000100200000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 214, 215, 217, 219, 220, 226, 230, 231, 233, 234, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 214, 215, 217, 219, 220, 226, 230, 231, 233, 234, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 16585 (start 26) gridRef15x745 := runRef15x745

theorem grid : Lift.gate 241 18 26 frame split 111379
    (Carrier.stop 241 schedule gridRef15x745) = true := by decide +kernel

theorem entered : Lift.Entry rule 111379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-19,51,47⟩ 240 26 111379
    (Carrier.stop 241 schedule gridRef15x745) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111379 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 214, 215, 217, 219, 220, 226, 230, 231, 233, 234, 236]

theorem transferred : RawEntry witness split 111379 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111379 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=111379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111379+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=111379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111379 frame ∧
      Highway (fun i => orbit v (111379+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x745
