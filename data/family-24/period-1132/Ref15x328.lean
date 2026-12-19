import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x328 184 0xe00f01000000100200000000100200000100200000100200300000000000000100200300000000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 5061
#last_grid gridRef15x328 runRef15x328

namespace Ref15x328
def rule := Lift.literal 183 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 173, 176, 177, 180]
def split : Second.Split 13 := ⟨9,0,7,1,11,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f01000000100200000000100200000100200000100200300000000000000100200300000000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 173, 176, 177, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=183) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 173, 176, 177, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 5061 (start 20) gridRef15x328 := runRef15x328

theorem grid : Lift.gate 184 13 20 frame split 43819
    (Carrier.stop 184 schedule gridRef15x328) = true := by decide +kernel

theorem entered : Lift.Entry rule 43819 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,33,31⟩ 183 20 43819
    (Carrier.stop 184 schedule gridRef15x328) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43819 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43819 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 173, 176, 177, 180]

theorem transferred : RawEntry witness split 43819 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43819 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43819 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=43819) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43819+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=43819) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43819 frame ∧
      Highway (fun i => orbit v (43819+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x328
