import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x303 194 0x1001100000000000000000100000000100000000100200000100000100000000100200000000000100200300000000000100200000100200000100000100200300000100000100000100000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 4764
#last_grid gridRef17x303 runRef17x303

namespace Ref17x303
def rule := Lift.literal 193 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 159, 162, 163, 164, 168, 169, 170, 173, 174, 176, 178, 181, 182, 184, 185, 187, 188, 189, 190, 191]
def split : Second.Split 15 := ⟨1,4,15,11,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001100000000000000000100000000100000000100200000100000100000000100200000000000100200300000000000100200000100200000100000100200300000100000100000100000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 159, 162, 163, 164, 168, 169, 170, 173, 174, 176, 178, 181, 182, 184, 185, 187, 188, 189, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=193) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 159, 162, 163, 164, 168, 169, 170, 173, 174, 176, 178, 181, 182, 184, 185, 187, 188, 189, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 4764 (start 27) gridRef17x303 := runRef17x303

theorem grid : Lift.gate 194 19 27 frame split 43525
    (Carrier.stop 194 schedule gridRef17x303) = true := by decide +kernel

theorem entered : Lift.Entry rule 43525 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-13,36,30⟩ 193 27 43525
    (Carrier.stop 194 schedule gridRef17x303) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43525 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43525 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 150, 154, 156, 159, 162, 163, 164, 168, 169, 170, 173, 174, 176, 178, 181, 182, 184, 185, 187, 188, 189, 190, 191]

theorem transferred : RawEntry witness split 43525 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43525 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43525 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=43525) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43525+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=43525) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43525 frame ∧
      Highway (fun i => orbit v (43525+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x303
