import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x434 168 0xe00000100000000000000000000100200000100000000000000100000100200000100200300000100000100000100000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 3927
#last_grid gridRef15x434 runRef15x434

namespace Ref15x434
def rule := Lift.literal 167 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 146, 149, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 166]
def split : Second.Split 13 := ⟨8,4,13,2,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100000000000000000000100200000100000000000000100000100200000100200300000100000100000100000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 146, 149, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 146, 149, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 3927 (start 11) gridRef15x434 := runRef15x434

theorem grid : Lift.gate 168 13 11 frame split 41651
    (Carrier.stop 168 schedule gridRef15x434) = true := by decide +kernel

theorem entered : Lift.Entry rule 41651 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,30,38⟩ 167 11 41651
    (Carrier.stop 168 schedule gridRef15x434) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41651 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41651 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 146, 149, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 166]

theorem transferred : RawEntry witness split 41651 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41651 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41651 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41651) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41651+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41651) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41651 frame ∧
      Highway (fun i => orbit v (41651+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x434
