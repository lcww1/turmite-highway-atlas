import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x091 186 0xe00f01001100000100200300000000100200300400500600700000100000000000000000000000100200300400000000000000100000000000000100000100200300000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 6037
#last_grid gridRef15x091 runRef15x091

namespace Ref15x091
def rule := Lift.literal 185 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 145, 147, 148, 149, 150, 152, 153, 154, 155, 160, 161, 162, 163, 164, 165, 166, 168, 176, 177, 181]
def split : Second.Split 13 := ⟨10,5,6,0,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f01001100000100200300000000100200300400500600700000100000000000000000000000100200300400000000000000100000000000000100000100200300000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 145, 147, 148, 149, 150, 152, 153, 154, 155, 160, 161, 162, 163, 164, 165, 166, 168, 176, 177, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 145, 147, 148, 149, 150, 152, 153, 154, 155, 160, 161, 162, 163, 164, 165, 166, 168, 176, 177, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 6037 (start 22) gridRef15x091 := runRef15x091

theorem grid : Lift.gate 186 13 22 frame split 46007
    (Carrier.stop 186 schedule gridRef15x091) = true := by decide +kernel

theorem entered : Lift.Entry rule 46007 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-12,35,30⟩ 185 22 46007
    (Carrier.stop 186 schedule gridRef15x091) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46007 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46007 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 145, 147, 148, 149, 150, 152, 153, 154, 155, 160, 161, 162, 163, 164, 165, 166, 168, 176, 177, 181]

theorem transferred : RawEntry witness split 46007 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46007 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46007 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46007) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46007+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46007) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46007 frame ∧
      Highway (fun i => orbit v (46007+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x091
