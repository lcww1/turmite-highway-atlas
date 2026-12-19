import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x494 144 0xd00000100200300400500000100200000100200000100000000000100200000000100200000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1399
#last_grid gridRef14x494 runRef14x494

namespace Ref14x494
def rule := Lift.literal 143 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 123, 126, 127, 128, 130, 133, 136, 142]
def split : Second.Split 12 := ⟨6,5,12,3,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100200300400500000100200000100200000100000000000100200000000100200000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 123, 126, 127, 128, 130, 133, 136, 142]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=143) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 123, 126, 127, 128, 130, 133, 136, 142]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 1399 (start 11) gridRef14x494 := runRef14x494

theorem grid : Lift.gate 144 13 11 frame split 17347
    (Carrier.stop 144 schedule gridRef14x494) = true := by decide +kernel

theorem entered : Lift.Entry rule 17347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 143 11 17347
    (Carrier.stop 144 schedule gridRef14x494) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17347 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 142 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 122, 123, 126, 127, 128, 130, 133, 136, 142]

theorem transferred : RawEntry witness split 17347 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17347 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=17347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17347+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=17347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17347 frame ∧
      Highway (fun i => orbit v (17347+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x494
