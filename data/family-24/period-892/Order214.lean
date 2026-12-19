import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder214 144 0xb00c00d00e00000100000100000000000100200300400500000000000000100000100200000000100200000000000000000100200000100000000100200000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 5201
#last_grid gridOrder214 runOrder214

namespace Order214
def rule := Lift.literal 143 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 133, 134, 135, 137, 139]
def split : Second.Split 10 := ⟨5,7,5,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00c00d00e00000100000100000000000100200300400500000000000000100000100200000000100200000000000000000100200000100000000100200000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 133, 134, 135, 137, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=143) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 133, 134, 135, 137, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 5201 (start 22) gridOrder214 := runOrder214

theorem grid : Lift.gate 144 15 22 frame split 37898
    (Carrier.stop 144 schedule gridOrder214) = true := by decide +kernel

theorem entered : Lift.Entry rule 37898 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,33,34⟩ 143 22 37898
    (Carrier.stop 144 schedule gridOrder214) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37898 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37898 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 133, 134, 135, 137, 139]

theorem transferred : RawEntry witness split 37898 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37898 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37898 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37898) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37898+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37898) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37898 frame ∧
      Highway (fun i => orbit v (37898+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order214
