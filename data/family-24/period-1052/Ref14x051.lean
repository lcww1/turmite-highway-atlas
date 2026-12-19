import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x051 195 0xd00e00000000100200300400000000100000000000000100000000100000000100000000100200000000000100000100200000000000000000100000100000100200000100000100200300400000100000000100200000000100200000100200300400000100000000000000100200300000000100200000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1909
#last_grid gridRef14x051 runRef14x051

namespace Ref14x051
def rule := Lift.literal 194 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 177, 178, 180, 181, 182, 183, 185, 186, 191, 192]
def split : Second.Split 12 := ⟨0,3,12,9,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000100200300400000000100000000000000100000000100000000100000000100200000000000100000100200000000000000000100000100000100200000100000100200300400000100000000100200000000100200000100200300400000100000000000000100200300000000100200000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 177, 178, 180, 181, 182, 183, 185, 186, 191, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=194) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 177, 178, 180, 181, 182, 183, 185, 186, 191, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 1909 (start 11) gridRef14x051 := runRef14x051

theorem grid : Lift.gate 195 13 11 frame split 19511
    (Carrier.stop 195 schedule gridRef14x051) = true := by decide +kernel

theorem entered : Lift.Entry rule 19511 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,22,24⟩ 194 11 19511
    (Carrier.stop 195 schedule gridRef14x051) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19511 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19511 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 192 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 177, 178, 180, 181, 182, 183, 185, 186, 191, 192]

theorem transferred : RawEntry witness split 19511 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19511 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19511 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=19511) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19511+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=19511) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19511 frame ∧
      Highway (fun i => orbit v (19511+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x051
