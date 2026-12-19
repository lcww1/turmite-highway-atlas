import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x220 212 0xe00f01000000000100200000100200000100200300000000100200000100000100000100200000000000000000000100000000000100000100000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 8652
#last_grid gridRef15x220 runRef15x220

namespace Ref15x220
def rule := Lift.literal 211 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181, 182, 183, 184, 185, 186, 189, 191, 193, 196, 197, 201, 204, 207, 208]
def split : Second.Split 13 := ⟨9,8,3,1,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f01000000000100200000100200000100200300000000100200000100000100000100200000000000000000000100000000000100000100000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181, 182, 183, 184, 185, 186, 189, 191, 193, 196, 197, 201, 204, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181, 182, 183, 184, 185, 186, 189, 191, 193, 196, 197, 201, 204, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 8652 (start 23) gridRef15x220 := runRef15x220

theorem grid : Lift.gate 212 18 23 frame split 62789
    (Carrier.stop 212 schedule gridRef15x220) = true := by decide +kernel

theorem entered : Lift.Entry rule 62789 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,37,42⟩ 211 23 62789
    (Carrier.stop 212 schedule gridRef15x220) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62789 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62789 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181, 182, 183, 184, 185, 186, 189, 191, 193, 196, 197, 201, 204, 207, 208]

theorem transferred : RawEntry witness split 62789 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62789 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62789 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62789) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62789+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62789) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62789 frame ∧
      Highway (fun i => orbit v (62789+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x220
