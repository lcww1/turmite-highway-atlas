import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x098 157 0xe00000100000000000000100000100000000000100000100000100000100000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4979
#last_grid gridRef15x098 runRef15x098

namespace Ref15x098
def rule := Lift.literal 156 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 148, 150, 151, 152, 153, 155]
def split : Second.Split 13 := ⟨10,4,13,0,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100000000000000100000100000000000100000100000100000100000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 148, 150, 151, 152, 153, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=156) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 148, 150, 151, 152, 153, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 4979 (start 13) gridRef15x098 := runRef15x098

theorem grid : Lift.gate 157 13 13 frame split 50943
    (Carrier.stop 157 schedule gridRef15x098) = true := by decide +kernel

theorem entered : Lift.Entry rule 50943 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,32,41⟩ 156 13 50943
    (Carrier.stop 157 schedule gridRef15x098) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50943 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50943 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 138, 140, 142, 144, 145, 146, 148, 150, 151, 152, 153, 155]

theorem transferred : RawEntry witness split 50943 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50943 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50943 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50943) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50943+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50943) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50943 frame ∧
      Highway (fun i => orbit v (50943+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x098
