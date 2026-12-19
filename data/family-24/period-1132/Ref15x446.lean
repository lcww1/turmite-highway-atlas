import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x446 217 0xe00000100200000000100200300000000100200300000000000000000000100200300000100000100000100200300000100200000000100000000000000100000100200300400000100200300400000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 2920
#last_grid gridRef15x446 runRef15x446

namespace Ref15x446
def rule := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 201, 202, 206, 207, 211, 212, 215]
def split : Second.Split 13 := ⟨8,4,1,2,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xe00000100200000000100200300000000100200300000000000000000000100200300000100000100000100200300000100200000000100000000000000100000100200300400000100200300400000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 201, 202, 206, 207, 211, 212, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=216) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 201, 202, 206, 207, 211, 212, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 2920 (start 13) gridRef15x446 := runRef15x446

theorem grid : Lift.gate 217 18 13 frame split 32302
    (Carrier.stop 217 schedule gridRef15x446) = true := by decide +kernel

theorem entered : Lift.Entry rule 32302 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,32,26⟩ 216 13 32302
    (Carrier.stop 217 schedule gridRef15x446) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32302 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32302 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 201, 202, 206, 207, 211, 212, 215]

theorem transferred : RawEntry witness split 32302 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32302 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32302 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32302) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32302+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32302) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32302 frame ∧
      Highway (fun i => orbit v (32302+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x446
