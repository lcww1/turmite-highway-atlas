import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x124 162 0xe00000000100200300400000100200300000000100200000100000000100000000100200300000100200000100000100200000100200000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 2903
#last_grid gridRef15x124 runRef15x124

namespace Ref15x124
def rule := Lift.literal 161 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 128, 131, 133, 136, 140, 141, 143, 144, 146, 149, 150, 154, 159, 160]
def split : Second.Split 13 := ⟨10,3,1,0,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xe00000000100200300400000100200300000000100200000100000000100000000100200300000100200000100000100200000100200000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 128, 131, 133, 136, 140, 141, 143, 144, 146, 149, 150, 154, 159, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=161) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 128, 131, 133, 136, 140, 141, 143, 144, 146, 149, 150, 154, 159, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 2903 (start 23) gridRef15x124 := runRef15x124

theorem grid : Lift.gate 162 13 23 frame split 36359
    (Carrier.stop 162 schedule gridRef15x124) = true := by decide +kernel

theorem entered : Lift.Entry rule 36359 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,30,37⟩ 161 23 36359
    (Carrier.stop 162 schedule gridRef15x124) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36359 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36359 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 128, 131, 133, 136, 140, 141, 143, 144, 146, 149, 150, 154, 159, 160]

theorem transferred : RawEntry witness split 36359 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36359 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36359 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36359) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36359+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36359) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36359 frame ∧
      Highway (fun i => orbit v (36359+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x124
