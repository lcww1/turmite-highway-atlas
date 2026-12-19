import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x573 150 0xe00f00000100000000000100000100000000000100000100200000000000000000100200000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2325
#last_grid gridRef15x573 runRef15x573

namespace Ref15x573
def rule := Lift.literal 149 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 128, 129, 130, 131, 132, 135, 137, 138, 139, 141, 143, 144, 145, 147]
def split : Second.Split 13 := ⟨3,4,13,7,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000100000000000100000100000000000100000100200000000000000000100200000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 128, 129, 130, 131, 132, 135, 137, 138, 139, 141, 143, 144, 145, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=149) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 128, 129, 130, 131, 132, 135, 137, 138, 139, 141, 143, 144, 145, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 2325 (start 11) gridRef15x573 := runRef15x573

theorem grid : Lift.gate 150 13 11 frame split 29079
    (Carrier.stop 150 schedule gridRef15x573) = true := by decide +kernel

theorem entered : Lift.Entry rule 29079 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,29,30⟩ 149 11 29079
    (Carrier.stop 150 schedule gridRef15x573) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29079 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29079 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 128, 129, 130, 131, 132, 135, 137, 138, 139, 141, 143, 144, 145, 147]

theorem transferred : RawEntry witness split 29079 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29079 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29079 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29079) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29079+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29079) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29079 frame ∧
      Highway (fun i => orbit v (29079+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x573
