import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x298 192 0xd00e00f00000100200300000000000000000100200000100000100000000000100200300400000100200000000000100000100000000000000000000000000000100200000100200300000100200300000000000000000100200300400500000000100000000000100200000100000000000000000000100200000100200300400000100200300400000100200000100200000000000000100200000000000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 3853
#last_grid gridRef14x298 runRef14x298

namespace Ref14x298
def rule := Lift.literal 191 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94, 97, 100, 105, 110, 113, 114, 115, 116, 117, 118, 120, 123, 124, 125, 127, 128, 134, 135, 136, 137, 138, 142, 146, 149, 150, 151, 152, 153, 154, 155, 156, 157, 159, 161, 162, 163, 166, 171, 172, 173, 175, 177, 180, 181, 182, 183, 184, 188]
def split : Second.Split 12 := ⟨2,0,12,7,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f00000100200300000000000000000100200000100000100000000000100200300400000100200000000000100000100000000000000000000000000000100200000100200300000100200300000000000000000100200300400500000000100000000000100200000100000000000000000000100200000100200300400000100200300400000100200000100200000000000000100200000000000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94, 97, 100, 105, 110, 113, 114, 115, 116, 117, 118, 120, 123, 124, 125, 127, 128, 134, 135, 136, 137, 138, 142, 146, 149, 150, 151, 152, 153, 154, 155, 156, 157, 159, 161, 162, 163, 166, 171, 172, 173, 175, 177, 180, 181, 182, 183, 184, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=191) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94, 97, 100, 105, 110, 113, 114, 115, 116, 117, 118, 120, 123, 124, 125, 127, 128, 134, 135, 136, 137, 138, 142, 146, 149, 150, 151, 152, 153, 154, 155, 156, 157, 159, 161, 162, 163, 166, 171, 172, 173, 175, 177, 180, 181, 182, 183, 184, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 3853 (start 11) gridRef14x298 := runRef14x298

theorem grid : Lift.gate 192 13 11 frame split 36023
    (Carrier.stop 192 schedule gridRef14x298) = true := by decide +kernel

theorem entered : Lift.Entry rule 36023 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,32,36⟩ 191 11 36023
    (Carrier.stop 192 schedule gridRef14x298) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36023 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36023 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94, 97, 100, 105, 110, 113, 114, 115, 116, 117, 118, 120, 123, 124, 125, 127, 128, 134, 135, 136, 137, 138, 142, 146, 149, 150, 151, 152, 153, 154, 155, 156, 157, 159, 161, 162, 163, 166, 171, 172, 173, 175, 177, 180, 181, 182, 183, 184, 188]

theorem transferred : RawEntry witness split 36023 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36023 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36023 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36023) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36023+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36023) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36023 frame ∧
      Highway (fun i => orbit v (36023+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x298
