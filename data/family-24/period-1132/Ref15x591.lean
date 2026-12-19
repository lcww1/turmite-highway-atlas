import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x591 221 0xe00000000000000000000100000000000100200300400000000100200300400000100000000000100000100200000000100000000100200000000000000000100200000000100200300400000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 11099
#last_grid gridRef15x591 runRef15x591

namespace Ref15x591
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 211, 212, 214, 215, 216, 217, 218, 219]
def split : Second.Split 13 := ⟨7,5,10,3,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00000000000000000000100000000000100200300400000000100200300400000100000000000100000100200000000100000000100200000000000000000100200000000100200300400000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 211, 212, 214, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 211, 212, 214, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 11099 (start 23) gridRef15x591 := runRef15x591

theorem grid : Lift.gate 221 16 23 frame split 79679
    (Carrier.stop 221 schedule gridRef15x591) = true := by decide +kernel

theorem entered : Lift.Entry rule 79679 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,49,38⟩ 220 23 79679
    (Carrier.stop 221 schedule gridRef15x591) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79679 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79679 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 211, 212, 214, 215, 216, 217, 218, 219]

theorem transferred : RawEntry witness split 79679 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79679 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79679 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79679) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79679+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=79679) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79679 frame ∧
      Highway (fun i => orbit v (79679+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x591
