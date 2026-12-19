import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x241 238 0xe00f01001101201301401500000000100200300400500600700000100000100200000100200300000000000100200300400000100000000000100200300000100000100200000100200300400000100000100200300000000100200300400500600700800000000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 27 "" 16384 13176
#last_grid gridRef15x241 runRef15x241

namespace Ref15x241
def rule := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 191, 194, 196, 200, 201, 202, 204, 209, 210, 211, 215, 218, 220, 228, 229]
def split : Second.Split 13 := ⟨1,5,3,9,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00f01001101201301401500000000100200300400500600700000100000100200000100200300000000000100200300400000100000000000100200300000100000100200000100200300400000100000100200300000000100200300400500600700800000000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 191, 194, 196, 200, 201, 202, 204, 209, 210, 211, 215, 218, 220, 228, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 191, 194, 196, 200, 201, 202, 204, 209, 210, 211, 215, 218, 220, 228, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 13176 (start 27) gridRef15x241 := runRef15x241

theorem grid : Lift.gate 238 17 27 frame split 82541
    (Carrier.stop 238 schedule gridRef15x241) = true := by decide +kernel

theorem entered : Lift.Entry rule 82541 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-19,40,42⟩ 237 27 82541
    (Carrier.stop 238 schedule gridRef15x241) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82541 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82541 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 191, 194, 196, 200, 201, 202, 204, 209, 210, 211, 215, 218, 220, 228, 229]

theorem transferred : RawEntry witness split 82541 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82541 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82541 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=82541) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82541+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=82541) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82541 frame ∧
      Highway (fun i => orbit v (82541+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x241
