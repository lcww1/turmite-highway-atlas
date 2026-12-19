import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x569 195 0xd00000000000100000100000000100200300400500000100200300400500000000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 6712
#last_grid gridRef14x569 runRef14x569

namespace Ref14x569
def rule := Lift.literal 194 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 187, 189, 191, 192, 193]
def split : Second.Split 12 := ⟨3,10,10,6,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-6),.south⟩
def schedule := 0xd00000000000100000100000000100200300400500000100200300400500000000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 187, 189, 191, 192, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=194) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 187, 189, 191, 192, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 6712 (start 28) gridRef14x569 := runRef14x569

theorem grid : Lift.gate 195 14 28 frame split 58197
    (Carrier.stop 195 schedule gridRef14x569) = true := by decide +kernel

theorem entered : Lift.Entry rule 58197 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-8,44,35⟩ 194 28 58197
    (Carrier.stop 195 schedule gridRef14x569) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58197 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58197 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 187, 189, 191, 192, 193]

theorem transferred : RawEntry witness split 58197 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58197 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58197 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=58197) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58197+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=58197) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58197 frame ∧
      Highway (fun i => orbit v (58197+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x569
