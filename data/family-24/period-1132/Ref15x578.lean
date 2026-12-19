import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x578 241 0xe00f01000000000000000100000000100000100000100000000100000100200000100200000000100000000100200300000100200300400000000000000000000000000000100200300000000100000000100200000000000100000000000100200300400500000000000000000100200300000100000100200300000000100200300400500600000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 17899
#last_grid gridRef15x578 runRef15x578

namespace Ref15x578
def rule := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 184, 187, 188, 190, 191, 195, 196, 197, 198, 199, 200, 201, 202, 203, 208, 212, 213, 215, 216, 219, 222, 224, 225, 227, 229, 231, 232, 234, 235, 236, 237]
def split : Second.Split 13 := ⟨3,5,4,7,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01000000000000000100000000100000100000100000000100000100200000100200000000100000000100200300000100200300400000000000000000000000000000100200300000000100000000100200000000000100000000000100200300400500000000000000000100200300000100000100200300000000100200300400500600000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 184, 187, 188, 190, 191, 195, 196, 197, 198, 199, 200, 201, 202, 203, 208, 212, 213, 215, 216, 219, 222, 224, 225, 227, 229, 231, 232, 234, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 184, 187, 188, 190, 191, 195, 196, 197, 198, 199, 200, 201, 202, 203, 208, 212, 213, 215, 216, 219, 222, 224, 225, 227, 229, 231, 232, 234, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 17899 (start 18) gridRef15x578 := runRef15x578

theorem grid : Lift.gate 241 18 18 frame split 112911
    (Carrier.stop 241 schedule gridRef15x578) = true := by decide +kernel

theorem entered : Lift.Entry rule 112911 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-23,51,45⟩ 240 18 112911
    (Carrier.stop 241 schedule gridRef15x578) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112911 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112911 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 162, 164, 168, 169, 170, 171, 172, 178, 179, 180, 182, 183, 184, 187, 188, 190, 191, 195, 196, 197, 198, 199, 200, 201, 202, 203, 208, 212, 213, 215, 216, 219, 222, 224, 225, 227, 229, 231, 232, 234, 235, 236, 237]

theorem transferred : RawEntry witness split 112911 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112911 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112911 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=112911) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112911+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=112911) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112911 frame ∧
      Highway (fun i => orbit v (112911+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x578
