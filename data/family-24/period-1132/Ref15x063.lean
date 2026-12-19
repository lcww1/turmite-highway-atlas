import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x063 196 0xe00f00000000000000000000000000000100200000000000000100000100200000000000000100200000100000100000000100000100200000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 25 "" 16384 6805
#last_grid gridRef15x063 runRef15x063

namespace Ref15x063
def rule := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 161, 163, 164, 166, 168, 171, 172, 173, 174, 177, 179, 180, 181, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193]
def split : Second.Split 13 := ⟨0,4,7,10,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f00000000000000000000000000000100200000000000000100000100200000000000000100200000100000100000000100000100200000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 161, 163, 164, 166, 168, 171, 172, 173, 174, 177, 179, 180, 181, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 161, 163, 164, 166, 168, 171, 172, 173, 174, 177, 179, 180, 181, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 6805 (start 25) gridRef15x063 := runRef15x063

theorem grid : Lift.gate 196 13 25 frame split 53267
    (Carrier.stop 196 schedule gridRef15x063) = true := by decide +kernel

theorem entered : Lift.Entry rule 53267 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-14,38,33⟩ 195 25 53267
    (Carrier.stop 196 schedule gridRef15x063) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53267 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53267 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 161, 163, 164, 166, 168, 171, 172, 173, 174, 177, 179, 180, 181, 182, 185, 186, 187, 188, 189, 190, 191, 192, 193]

theorem transferred : RawEntry witness split 53267 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53267 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53267 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53267) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53267+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53267) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53267 frame ∧
      Highway (fun i => orbit v (53267+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x063
