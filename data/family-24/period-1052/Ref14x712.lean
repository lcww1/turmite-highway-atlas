import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x712 207 0xd00000100200300400000000100000000100200000100200000000000100200300000100000000000100200000000100200300000100200300400500000000000000100200300400000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 16723
#last_grid gridRef14x712 runRef14x712

namespace Ref14x712
def rule := Lift.literal 206 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 163, 164, 165, 166, 172, 176, 177, 180, 181, 182, 184, 188, 189, 190, 193, 196, 197, 199, 200, 205]
def split : Second.Split 12 := ⟨5,0,2,4,10,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xd00000100200300400000000100000000100200000100200000000000100200300000100000000000100200000000100200300000100200300400500000000000000100200300400000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 163, 164, 165, 166, 172, 176, 177, 180, 181, 182, 184, 188, 189, 190, 193, 196, 197, 199, 200, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=206) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 163, 164, 165, 166, 172, 176, 177, 180, 181, 182, 184, 188, 189, 190, 193, 196, 197, 199, 200, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 16723 (start 28) gridRef14x712 := runRef14x712

theorem grid : Lift.gate 207 21 28 frame split 130799
    (Carrier.stop 207 schedule gridRef14x712) = true := by decide +kernel

theorem entered : Lift.Entry rule 130799 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-26,51,59⟩ 206 28 130799
    (Carrier.stop 207 schedule gridRef14x712) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 130799 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 130799 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 163, 164, 165, 166, 172, 176, 177, 180, 181, 182, 184, 188, 189, 190, 193, 196, 197, 199, 200, 205]

theorem transferred : RawEntry witness split 130799 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 130799 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 130799 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=130799) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (130799+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=130799) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 130799 frame ∧
      Highway (fun i => orbit v (130799+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x712
