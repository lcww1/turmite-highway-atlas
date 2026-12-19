import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x103 165 0xd00e00f01001100000100200300400500600700800900a00b00c00d00e00000000100000000000100000100000100200000000100000100200000000100000000000000100200300400500000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2142
#last_grid gridRef14x103 runRef14x103

namespace Ref14x103
def rule := Lift.literal 164 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 125, 126, 129, 131, 132, 135, 137, 139, 140, 141, 143, 144, 159]
def split : Second.Split 12 := ⟨9,3,0,0,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00f01001100000100200300400500600700800900a00b00c00d00e00000000100000000000100000100000100200000000100000100200000000100000000000000100200300400500000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 125, 126, 129, 131, 132, 135, 137, 139, 140, 141, 143, 144, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 125, 126, 129, 131, 132, 135, 137, 139, 140, 141, 143, 144, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 2142 (start 11) gridRef14x103 := runRef14x103

theorem grid : Lift.gate 165 14 11 frame split 23345
    (Carrier.stop 165 schedule gridRef14x103) = true := by decide +kernel

theorem entered : Lift.Entry rule 23345 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,25,29⟩ 164 11 23345
    (Carrier.stop 165 schedule gridRef14x103) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23345 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23345 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 125, 126, 129, 131, 132, 135, 137, 139, 140, 141, 143, 144]

theorem transferred : RawEntry witness split 23345 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23345 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23345 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23345) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23345+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23345) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23345 frame ∧
      Highway (fun i => orbit v (23345+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x103
