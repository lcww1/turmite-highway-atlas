import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x000 161 0xd00e00000000100200000100000000100200300400000000000100000100000100000100000100200000100200000000100200300400000000000000000100200000100200000000000000100200000000000100200000000000000000000000100200300400000100200300000000000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 2639
#last_grid gridRef14x000 runRef14x000

namespace Ref14x000
def rule := Lift.literal 160 [12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 88, 92, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 111, 112, 113, 114, 117, 120, 121, 122, 123, 124, 129, 130, 133, 136, 138, 140, 142, 144, 145, 146, 151, 152, 154, 157, 158]
def split : Second.Split 12 := ⟨0,0,0,9,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,15),.west⟩
def schedule := 0xd00e00000000100200000100000000100200300400000000000100000100000100000100000100200000100200000000100200300400000000000000000100200000100200000000000000100200000000000100200000000000000000000000100200300400000100200300000000000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 88, 92, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 111, 112, 113, 114, 117, 120, 121, 122, 123, 124, 129, 130, 133, 136, 138, 140, 142, 144, 145, 146, 151, 152, 154, 157, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=160) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 88, 92, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 111, 112, 113, 114, 117, 120, 121, 122, 123, 124, 129, 130, 133, 136, 138, 140, 142, 144, 145, 146, 151, 152, 154, 157, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 2639 (start 12) gridRef14x000 := runRef14x000

theorem grid : Lift.gate 161 15 12 frame split 28954
    (Carrier.stop 161 schedule gridRef14x000) = true := by decide +kernel

theorem entered : Lift.Entry rule 28954 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,31,34⟩ 160 12 28954
    (Carrier.stop 161 schedule gridRef14x000) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28954 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28954 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 88, 92, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 111, 112, 113, 114, 117, 120, 121, 122, 123, 124, 129, 130, 133, 136, 138, 140, 142, 144, 145, 146, 151, 152, 154, 157, 158]

theorem transferred : RawEntry witness split 28954 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28954 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28954 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28954) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28954+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28954) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28954 frame ∧
      Highway (fun i => orbit v (28954+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x000
