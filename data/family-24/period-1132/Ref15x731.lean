import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x731 242 0xe00f00000100200000000000000000100200000000100000000100000000100000000100200300000100200300000000100200000100200000100200300400000100000000000100000100200000000100000000100200000000000000000100200000000100200300400000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 13406
#last_grid gridRef15x731 runRef15x731

namespace Ref15x731
def rule := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 207, 210, 211, 215, 219, 220, 222, 223, 225, 226, 228, 229, 232, 233, 234, 235, 236, 239]
def split : Second.Split 13 := ⟨4,4,3,6,7,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f00000100200000000000000000100200000000100000000100000000100000000100200300000100200300000000100200000100200000100200300400000100000000000100000100200000000100000000100200000000000000000100200000000100200300400000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 207, 210, 211, 215, 219, 220, 222, 223, 225, 226, 228, 229, 232, 233, 234, 235, 236, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 207, 210, 211, 215, 219, 220, 222, 223, 225, 226, 228, 229, 232, 233, 234, 235, 236, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 13406 (start 26) gridRef15x731 := runRef15x731

theorem grid : Lift.gate 242 15 26 frame split 93149
    (Carrier.stop 242 schedule gridRef15x731) = true := by decide +kernel

theorem entered : Lift.Entry rule 93149 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,52,39⟩ 241 26 93149
    (Carrier.stop 242 schedule gridRef15x731) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93149 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93149 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 207, 210, 211, 215, 219, 220, 222, 223, 225, 226, 228, 229, 232, 233, 234, 235, 236, 239]

theorem transferred : RawEntry witness split 93149 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93149 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93149 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93149) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93149+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93149) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93149 frame ∧
      Highway (fun i => orbit v (93149+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x731
