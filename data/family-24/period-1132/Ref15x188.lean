import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x188 196 0xe00f00000100200000000100200300000000100000100000100200300400500000000100000100200300000100000100200000000000100000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 7028
#last_grid gridRef15x188 runRef15x188

namespace Ref15x188
def rule := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 160, 161, 162, 165, 167, 171, 173, 174, 180, 182, 184, 185, 189, 190, 193]
def split : Second.Split 13 := ⟨9,10,7,1,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f00000100200000000100200300000000100000100000100200300400500000000100000100200300000100000100200000000000100000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 160, 161, 162, 165, 167, 171, 173, 174, 180, 182, 184, 185, 189, 190, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 160, 161, 162, 165, 167, 171, 173, 174, 180, 182, 184, 185, 189, 190, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 7028 (start 23) gridRef15x188 := runRef15x188

theorem grid : Lift.gate 196 13 23 frame split 55657
    (Carrier.stop 196 schedule gridRef15x188) = true := by decide +kernel

theorem entered : Lift.Entry rule 55657 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,36,35⟩ 195 23 55657
    (Carrier.stop 196 schedule gridRef15x188) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55657 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55657 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 160, 161, 162, 165, 167, 171, 173, 174, 180, 182, 184, 185, 189, 190, 193]

theorem transferred : RawEntry witness split 55657 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55657 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55657 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=55657) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55657+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=55657) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55657 frame ∧
      Highway (fun i => orbit v (55657+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x188
