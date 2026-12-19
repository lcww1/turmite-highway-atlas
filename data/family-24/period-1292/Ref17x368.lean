import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x368 190 0x1000000000000100200000100200000100000100200000000000000000100200000100200000100200300400000100000000100200000000000100200000000000100000100000100200000000100000100000000000000100200000000100000000000000000000100200300000000000100000100000000000100000100000100200300000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 4750
#last_grid gridRef17x368 runRef17x368

namespace Ref17x368
def rule := Lift.literal 189 [15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 186, 187, 188]
def split : Second.Split 15 := ⟨1,9,0,11,4,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-2),.south⟩
def schedule := 0x1000000000000100200000100200000100000100200000000000000000100200000100200000100200300400000100000000100200000000000100200000000000100000100000100200000000100000100000000000000100200000000100000000000000000000100200300000000000100000100000000000100000100000100200300000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 186, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=189) (rs:=[15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 186, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 4750 (start 26) gridRef17x368 := runRef17x368

theorem grid : Lift.gate 190 20 26 frame split 51501
    (Carrier.stop 190 schedule gridRef17x368) = true := by decide +kernel

theorem entered : Lift.Entry rule 51501 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-10,36,32⟩ 189 26 51501
    (Carrier.stop 190 schedule gridRef17x368) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51501 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51501 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [15, 32, 49, 66, 83, 101, 105, 107, 109, 110, 111, 113, 115, 116, 117, 121, 122, 123, 124, 125, 126, 128, 129, 132, 133, 134, 135, 137, 139, 140, 143, 145, 147, 148, 149, 152, 153, 154, 157, 158, 160, 165, 168, 171, 172, 173, 174, 175, 178, 180, 183, 186, 187, 188]

theorem transferred : RawEntry witness split 51501 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51501 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51501 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=51501) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51501+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=51501) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51501 frame ∧
      Highway (fun i => orbit v (51501+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x368
