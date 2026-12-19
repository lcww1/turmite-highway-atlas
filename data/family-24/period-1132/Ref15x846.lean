import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x846 206 0xe00f01000000100000000100200000000100200000000000000100000000100200000100200300400000100000100200000000100200300400500600000000100200300400000000000100200300400000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 25 "" 16384 9641
#last_grid gridRef15x846 runRef15x846

namespace Ref15x846
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 157, 158, 159, 164, 165, 172, 173, 176, 178, 183, 186, 187, 189, 190, 191, 192, 195, 196, 199, 200, 202]
def split : Second.Split 13 := ⟨5,0,6,5,11,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xe00f01000000100000000100200000000100200000000000000100000000100200000100200300400000100000100200000000100200300400500600000000100200300400000000000100200300400000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 157, 158, 159, 164, 165, 172, 173, 176, 178, 183, 186, 187, 189, 190, 191, 192, 195, 196, 199, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 157, 158, 159, 164, 165, 172, 173, 176, 178, 183, 186, 187, 189, 190, 191, 192, 195, 196, 199, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 9641 (start 25) gridRef15x846 := runRef15x846

theorem grid : Lift.gate 206 13 25 frame split 74599
    (Carrier.stop 206 schedule gridRef15x846) = true := by decide +kernel

theorem entered : Lift.Entry rule 74599 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,38,40⟩ 205 25 74599
    (Carrier.stop 206 schedule gridRef15x846) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74599 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74599 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 157, 158, 159, 164, 165, 172, 173, 176, 178, 183, 186, 187, 189, 190, 191, 192, 195, 196, 199, 200, 202]

theorem transferred : RawEntry witness split 74599 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74599 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74599 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74599) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74599+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74599) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74599 frame ∧
      Highway (fun i => orbit v (74599+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x846
