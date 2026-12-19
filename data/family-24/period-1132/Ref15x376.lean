import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x376 219 0xe00000100200000100200000100200000000100200000000000100000000000000100200000000100000100000100000000100000000100000000100000000000100000100200300400000000100200300000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 2674
#last_grid gridRef15x376 runRef15x376

namespace Ref15x376
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 174, 176, 177, 178, 180, 181, 183, 184, 186, 187, 189, 191, 193, 194, 197, 198, 199, 200, 202, 203, 204, 207, 208, 211, 214, 217]
def split : Second.Split 13 := ⟨8,9,1,2,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xe00000100200000100200000100200000000100200000000000100000000000000100200000000100000100000100000000100000000100000000100000000000100000100200300400000000100200300000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 174, 176, 177, 178, 180, 181, 183, 184, 186, 187, 189, 191, 193, 194, 197, 198, 199, 200, 202, 203, 204, 207, 208, 211, 214, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 174, 176, 177, 178, 180, 181, 183, 184, 186, 187, 189, 191, 193, 194, 197, 198, 199, 200, 202, 203, 204, 207, 208, 211, 214, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 2674 (start 12) gridRef15x376 := runRef15x376

theorem grid : Lift.gate 219 18 12 frame split 30646
    (Carrier.stop 219 schedule gridRef15x376) = true := by decide +kernel

theorem entered : Lift.Entry rule 30646 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,31,28⟩ 218 12 30646
    (Carrier.stop 219 schedule gridRef15x376) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30646 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30646 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 174, 176, 177, 178, 180, 181, 183, 184, 186, 187, 189, 191, 193, 194, 197, 198, 199, 200, 202, 203, 204, 207, 208, 211, 214, 217]

theorem transferred : RawEntry witness split 30646 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30646 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30646 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30646) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30646+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30646) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30646 frame ∧
      Highway (fun i => orbit v (30646+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x376
