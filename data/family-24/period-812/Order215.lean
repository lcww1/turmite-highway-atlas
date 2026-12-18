import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder215 126 0xa00b00c00d00000100200000100000000000000100000100000000100200000000100200300000100200000000000100200000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 3027
#last_grid gridOrder215 runOrder215

namespace Order215
def rule := Lift.literal 125 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 96, 97, 100, 104, 105, 108, 109, 111, 113, 114, 115, 116, 118, 121]
def split : Second.Split 9 := ⟨4,2,4,2,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00b00c00d00000100200000100000000000000100000100000000100200000000100200300000100200000000000100200000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 96, 97, 100, 104, 105, 108, 109, 111, 113, 114, 115, 116, 118, 121]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=125) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 96, 97, 100, 104, 105, 108, 109, 111, 113, 114, 115, 116, 118, 121]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 3027 (start 12) gridOrder215 := runOrder215

theorem grid : Lift.gate 126 13 12 frame split 23807
    (Carrier.stop 126 schedule gridOrder215) = true := by decide +kernel

theorem entered : Lift.Entry rule 23807 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-16,24,35⟩ 125 12 23807
    (Carrier.stop 126 schedule gridOrder215) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23807 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23807 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 121 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 96, 97, 100, 104, 105, 108, 109, 111, 113, 114, 115, 116, 118, 121]

theorem transferred : RawEntry witness split 23807 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23807 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23807 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23807) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23807+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23807) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23807 frame ∧
      Highway (fun i => orbit v (23807+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order215
