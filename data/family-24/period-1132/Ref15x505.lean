import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x505 222 0xe00000000100200000100200000000000000100000100000100200300400500000000000000100200300000100000100000100200300000100200000000100000000000000100000100200300400000100200300400000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 3832
#last_grid gridRef15x505 runRef15x505

namespace Ref15x505
def rule := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 206, 208, 210, 211, 212, 213, 216, 219, 220]
def split : Second.Split 13 := ⟨3,0,1,7,11,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xe00000000100200000100200000000000000100000100000100200300400500000000000000100200300000100000100000100200300000100200000000100000000000000100000100200300400000100200300400000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 206, 208, 210, 211, 212, 213, 216, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 206, 208, 210, 211, 212, 213, 216, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 3832 (start 13) gridRef15x505 := runRef15x505

theorem grid : Lift.gate 222 20 13 frame split 39678
    (Carrier.stop 222 schedule gridRef15x505) = true := by decide +kernel

theorem entered : Lift.Entry rule 39678 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-17,32,30⟩ 221 13 39678
    (Carrier.stop 222 schedule gridRef15x505) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39678 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39678 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 199, 200, 206, 208, 210, 211, 212, 213, 216, 219, 220]

theorem transferred : RawEntry witness split 39678 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39678 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39678 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39678) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39678+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39678) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39678 frame ∧
      Highway (fun i => orbit v (39678+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x505
