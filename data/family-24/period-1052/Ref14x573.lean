import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x573 176 0xd00000100200300000100200300000100200300000100200300400500000000000100000000000000100000100000100200000000100200000000000000000100000100200300400500000000000000100000000000000000100200300400500600000000000000000100200000000100200000000100000000100200300400500600000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 5661
#last_grid gridRef14x573 runRef14x573

namespace Ref14x573
def rule := Lift.literal 175 [12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 149, 150, 151, 152, 154, 155, 156, 162, 166, 170, 174]
def split : Second.Split 12 := ⟨5,10,11,4,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,17),.west⟩
def schedule := 0xd00000100200300000100200300000100200300000100200300400500000000000100000000000000100000100000100200000000100200000000000000000100000100200300400500000000000000100000000000000000100200300400500600000000000000000100200000000100200000000100000000100200300400500600000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 149, 150, 151, 152, 154, 155, 156, 162, 166, 170, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=175) (rs:=[12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 149, 150, 151, 152, 154, 155, 156, 162, 166, 170, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 5661 (start 17) gridRef14x573 := runRef14x573

theorem grid : Lift.gate 176 16 17 frame split 45978
    (Carrier.stop 176 schedule gridRef14x573) = true := by decide +kernel

theorem entered : Lift.Entry rule 45978 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-13,33,35⟩ 175 17 45978
    (Carrier.stop 176 schedule gridRef14x573) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45978 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45978 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 149, 150, 151, 152, 154, 155, 156, 162, 166, 170, 174]

theorem transferred : RawEntry witness split 45978 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45978 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45978 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=45978) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45978+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=45978) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45978 frame ∧
      Highway (fun i => orbit v (45978+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x573
