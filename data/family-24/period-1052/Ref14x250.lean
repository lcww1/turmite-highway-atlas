import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x250 189 0xd00e00f01000000000000000100200300400500600700800900000100200300000000100000100200000100000100200000000100000000000000000100200000100000000000000100200300400500000100000000000000000100200000100000100000000100000000000000100000100000000100200300000100000000100000100200300000000000100000100000000000100200300000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 12221
#last_grid gridRef14x250 runRef14x250

namespace Ref14x250
def rule := Lift.literal 188 [12, 26, 40, 54, 68, 81, 83, 86, 90, 91, 92, 94, 96, 97, 98, 102, 104, 105, 107, 111, 112, 114, 116, 117, 118, 119, 121, 122, 124, 126, 129, 130, 131, 132, 133, 135, 141, 142, 143, 144, 146, 149, 150, 151, 152, 153, 155, 156, 159, 161, 164, 166, 167, 171, 181, 182, 183, 184]
def split : Second.Split 12 := ⟨1,8,3,8,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,7),.west⟩
def schedule := 0xd00e00f01000000000000000100200300400500600700800900000100200300000000100000100200000100000100200000000100000000000000000100200000100000000000000100200300400500000100000000000000000100200000100000100000000100000000000000100000100000000100200300000100000000100000100200300000000000100000100000000000100200300000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 83, 86, 90, 91, 92, 94, 96, 97, 98, 102, 104, 105, 107, 111, 112, 114, 116, 117, 118, 119, 121, 122, 124, 126, 129, 130, 131, 132, 133, 135, 141, 142, 143, 144, 146, 149, 150, 151, 152, 153, 155, 156, 159, 161, 164, 166, 167, 171, 181, 182, 183, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 83, 86, 90, 91, 92, 94, 96, 97, 98, 102, 104, 105, 107, 111, 112, 114, 116, 117, 118, 119, 121, 122, 124, 126, 129, 130, 131, 132, 133, 135, 141, 142, 143, 144, 146, 149, 150, 151, 152, 153, 155, 156, 159, 161, 164, 166, 167, 171, 181, 182, 183, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 12221 (start 26) gridRef14x250 := runRef14x250

theorem grid : Lift.gate 189 21 26 frame split 85130
    (Carrier.stop 189 schedule gridRef14x250) = true := by decide +kernel

theorem entered : Lift.Entry rule 85130 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-27,46,44⟩ 188 26 85130
    (Carrier.stop 189 schedule gridRef14x250) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85130 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85130 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [12, 26, 40, 54, 68, 81, 83, 86, 90, 91, 92, 94, 96, 97, 98, 102, 104, 105, 107, 111, 112, 114, 116, 117, 118, 119, 121, 122, 124, 126, 129, 130, 131, 132, 133, 135, 141, 142, 143, 144, 146, 149, 150, 151, 152, 153, 155, 156, 159, 161, 164, 166, 167, 171, 181, 182, 183, 184]

theorem transferred : RawEntry witness split 85130 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85130 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85130 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85130) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85130+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85130) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85130 frame ∧
      Highway (fun i => orbit v (85130+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x250
