import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x923 157 0xe00000000000100000000100200000100200300000100000100000000000000000000000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 3185
#last_grid gridRef15x923 runRef15x923

namespace Ref15x923
def rule := Lift.literal 156 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 134, 135, 136, 137, 138, 139, 141, 143, 147, 150, 151, 153, 154, 155]
def split : Second.Split 13 := ⟨5,5,13,5,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000000000100000000100200000100200300000100000100000000000000000000000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 134, 135, 136, 137, 138, 139, 141, 143, 147, 150, 151, 153, 154, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=156) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 134, 135, 136, 137, 138, 139, 141, 143, 147, 150, 151, 153, 154, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 3185 (start 17) gridRef15x923 := runRef15x923

theorem grid : Lift.gate 157 13 17 frame split 36843
    (Carrier.stop 157 schedule gridRef15x923) = true := by decide +kernel

theorem entered : Lift.Entry rule 36843 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,33,32⟩ 156 17 36843
    (Carrier.stop 157 schedule gridRef15x923) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36843 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36843 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 134, 135, 136, 137, 138, 139, 141, 143, 147, 150, 151, 153, 154, 155]

theorem transferred : RawEntry witness split 36843 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36843 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36843 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36843) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36843+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36843) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36843 frame ∧
      Highway (fun i => orbit v (36843+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x923
