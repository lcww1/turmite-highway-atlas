import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x572 221 0xd00e00f00000100000100000100200300400500000000100200300000000000000000100200300400500600000100000000000100000000000100000000000100000000100200000100200300000100000000100200000100000100000100200000000000000000000100200000000000000100000100000000100000100000000100200300400000000000000000100200300400500600700800900a00b00000100200300400500600000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 5105
#last_grid gridRef14x572 runRef14x572

namespace Ref14x572
def rule := Lift.literal 220 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 114, 126, 127, 128, 129, 130, 135, 136, 138, 140, 141, 143, 145, 146, 147, 148, 151, 152, 153, 154, 155, 156, 159, 161, 163, 166, 167, 169, 173, 176, 177, 179, 180, 181, 183, 184, 185, 187, 188, 189, 191, 198, 199, 200, 201, 202, 206, 207, 213, 215, 217]
def split : Second.Split 12 := ⟨5,10,12,4,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xd00e00f00000100000100000100200300400500000000100200300000000000000000100200300400500600000100000000000100000000000100000000000100000000100200000100200300000100000000100200000100000100000100200000000000000000000100200000000000000100000100000000100000100000000100200300400000000000000000100200300400500600700800900a00b00000100200300400500600000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 114, 126, 127, 128, 129, 130, 135, 136, 138, 140, 141, 143, 145, 146, 147, 148, 151, 152, 153, 154, 155, 156, 159, 161, 163, 166, 167, 169, 173, 176, 177, 179, 180, 181, 183, 184, 185, 187, 188, 189, 191, 198, 199, 200, 201, 202, 206, 207, 213, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 114, 126, 127, 128, 129, 130, 135, 136, 138, 140, 141, 143, 145, 146, 147, 148, 151, 152, 153, 154, 155, 156, 159, 161, 163, 166, 167, 169, 173, 176, 177, 179, 180, 181, 183, 184, 185, 187, 188, 189, 191, 198, 199, 200, 201, 202, 206, 207, 213, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 5105 (start 17) gridRef14x572 := runRef14x572

theorem grid : Lift.gate 221 13 17 frame split 38975
    (Carrier.stop 221 schedule gridRef14x572) = true := by decide +kernel

theorem entered : Lift.Entry rule 38975 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-22,32,32⟩ 220 17 38975
    (Carrier.stop 221 schedule gridRef14x572) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38975 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38975 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 114, 126, 127, 128, 129, 130, 135, 136, 138, 140, 141, 143, 145, 146, 147, 148, 151, 152, 153, 154, 155, 156, 159, 161, 163, 166, 167, 169, 173, 176, 177, 179, 180, 181, 183, 184, 185, 187, 188, 189, 191, 198, 199, 200, 201, 202, 206, 207, 213, 215, 217]

theorem transferred : RawEntry witness split 38975 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38975 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38975 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38975) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38975+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38975) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38975 frame ∧
      Highway (fun i => orbit v (38975+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x572
