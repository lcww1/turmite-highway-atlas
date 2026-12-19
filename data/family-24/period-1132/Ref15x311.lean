import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x311 222 0xe00000100000100000000100000000100200300400500000000000000000000000000000100000100200300400500000000000100200000100000100000100000000000000000000000000100000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 8507
#last_grid gridRef15x311 runRef15x311

namespace Ref15x311
def rule := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 181, 183, 185, 188, 189, 190, 196, 198, 199, 200, 201, 202, 203, 204, 205, 206, 212, 213, 215, 216, 218, 220]
def split : Second.Split 13 := ⟨9,1,10,1,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100000100000000100000000100200300400500000000000000000000000000000100000100200300400500000000000100200000100000100000100000000000000000000000000100000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 181, 183, 185, 188, 189, 190, 196, 198, 199, 200, 201, 202, 203, 204, 205, 206, 212, 213, 215, 216, 218, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 181, 183, 185, 188, 189, 190, 196, 198, 199, 200, 201, 202, 203, 204, 205, 206, 212, 213, 215, 216, 218, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 8507 (start 23) gridRef15x311 := runRef15x311

theorem grid : Lift.gate 222 14 23 frame split 62755
    (Carrier.stop 222 schedule gridRef15x311) = true := by decide +kernel

theorem entered : Lift.Entry rule 62755 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,39,35⟩ 221 23 62755
    (Carrier.stop 222 schedule gridRef15x311) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62755 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62755 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 181, 183, 185, 188, 189, 190, 196, 198, 199, 200, 201, 202, 203, 204, 205, 206, 212, 213, 215, 216, 218, 220]

theorem transferred : RawEntry witness split 62755 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62755 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62755 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62755) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62755+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62755) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62755 frame ∧
      Highway (fun i => orbit v (62755+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x311
