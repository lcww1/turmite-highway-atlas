import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x416 219 0xe00000100200000000100000100000100000100000000100000100200300000100000100200300400000100200300400000100000000000000100200300400000100200300000100200000100000100200300400000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 6413
#last_grid gridRef15x416 runRef15x416

namespace Ref15x416
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 181, 182, 183, 184, 186, 191, 196, 198, 202, 204, 205, 207, 209, 211, 213, 214, 217]
def split : Second.Split 13 := ⟨2,5,10,8,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100200000000100000100000100000100000000100000100200300000100000100200300400000100200300400000100000000000000100200300400000100200300000100200000100000100200300400000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 181, 182, 183, 184, 186, 191, 196, 198, 202, 204, 205, 207, 209, 211, 213, 214, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 181, 182, 183, 184, 186, 191, 196, 198, 202, 204, 205, 207, 209, 211, 213, 214, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 6413 (start 20) gridRef15x416 := runRef15x416

theorem grid : Lift.gate 219 15 20 frame split 51639
    (Carrier.stop 219 schedule gridRef15x416) = true := by decide +kernel

theorem entered : Lift.Entry rule 51639 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-16,33,36⟩ 218 20 51639
    (Carrier.stop 219 schedule gridRef15x416) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51639 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51639 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 181, 182, 183, 184, 186, 191, 196, 198, 202, 204, 205, 207, 209, 211, 213, 214, 217]

theorem transferred : RawEntry witness split 51639 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51639 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51639 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51639) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51639+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51639) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51639 frame ∧
      Highway (fun i => orbit v (51639+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x416
