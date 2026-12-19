import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x079 195 0x1001101200000000000100000100000000000000000100200000000100000000100000000000000000000000100000000000100200000100200300400500000100200000100000100000000000100000000100000100000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5900
#last_grid gridRef17x079 runRef17x079

namespace Ref17x079
def rule := Lift.literal 194 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 150, 153, 159, 162, 163, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 177, 178, 181, 182, 183, 184, 185, 187, 189, 190, 191]
def split : Second.Split 15 := ⟨0,4,15,12,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001101200000000000100000100000000000000000100200000000100000000100000000000000000000000100000000000100200000100200300400500000100200000100000100000000000100000000100000100000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 150, 153, 159, 162, 163, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 177, 178, 181, 182, 183, 184, 185, 187, 189, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=194) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 150, 153, 159, 162, 163, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 177, 178, 181, 182, 183, 184, 185, 187, 189, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 5900 (start 23) gridRef17x079 := runRef17x079

theorem grid : Lift.gate 195 22 23 frame split 54573
    (Carrier.stop 195 schedule gridRef17x079) = true := by decide +kernel

theorem entered : Lift.Entry rule 54573 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,37,35⟩ 194 23 54573
    (Carrier.stop 195 schedule gridRef17x079) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54573 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54573 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 137, 139, 141, 142, 144, 145, 146, 148, 150, 153, 159, 162, 163, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 177, 178, 181, 182, 183, 184, 185, 187, 189, 190, 191]

theorem transferred : RawEntry witness split 54573 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54573 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54573 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54573) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54573+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54573) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54573 frame ∧
      Highway (fun i => orbit v (54573+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x079
