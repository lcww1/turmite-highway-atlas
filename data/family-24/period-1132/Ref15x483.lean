import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x483 205 0xe00f00000100000000100000000000100200300000000100000000000000000000000100000100200000100000000000100200000000000000100200300400500000000000100200000000100200300400500600000100000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 25 "" 16384 10905
#last_grid gridRef15x483 runRef15x483

namespace Ref15x483
def rule := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 169, 170, 173, 174, 175, 177, 180, 182, 183, 184, 185, 186, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202]
def split : Second.Split 13 := ⟨8,1,6,2,10,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f00000100000000100000000000100200300000000100000000000000000000000100000100200000100000000000100200000000000000100200300400500000000000100200000000100200300400500600000100000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 169, 170, 173, 174, 175, 177, 180, 182, 183, 184, 185, 186, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 169, 170, 173, 174, 175, 177, 180, 182, 183, 184, 185, 186, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 10905 (start 25) gridRef15x483 := runRef15x483

theorem grid : Lift.gate 205 15 25 frame split 75419
    (Carrier.stop 205 schedule gridRef15x483) = true := by decide +kernel

theorem entered : Lift.Entry rule 75419 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,40,39⟩ 204 25 75419
    (Carrier.stop 205 schedule gridRef15x483) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75419 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75419 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 169, 170, 173, 174, 175, 177, 180, 182, 183, 184, 185, 186, 187, 188, 190, 191, 195, 196, 197, 199, 200, 202]

theorem transferred : RawEntry witness split 75419 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75419 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75419 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75419) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75419+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=75419) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75419 frame ∧
      Highway (fun i => orbit v (75419+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x483
