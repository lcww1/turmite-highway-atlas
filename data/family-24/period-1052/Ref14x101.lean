import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x101 196 0xd00000100000100200000000100200300400000000000000100000100200000000000100200000000000000100200000100200000000100200000100200000100200000100000100200000100200300000100200300400000000100200300000100200300400500000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 5017
#last_grid gridRef14x101 runRef14x101

namespace Ref14x101
def rule := Lift.literal 195 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 136, 137, 142, 146, 149, 151, 154, 157, 160, 161, 164, 167, 168, 169, 170, 173, 174, 175, 178, 180, 181, 182, 183, 188, 189, 192, 194]
def split : Second.Split 12 := ⟨9,3,2,0,7,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xd00000100000100200000000100200300400000000000000100000100200000000000100200000000000000100200000100200000000100200000100200000100200000100000100200000100200300000100200300400000000100200300000100200300400500000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 136, 137, 142, 146, 149, 151, 154, 157, 160, 161, 164, 167, 168, 169, 170, 173, 174, 175, 178, 180, 181, 182, 183, 188, 189, 192, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 136, 137, 142, 146, 149, 151, 154, 157, 160, 161, 164, 167, 168, 169, 170, 173, 174, 175, 178, 180, 181, 182, 183, 188, 189, 192, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 5017 (start 19) gridRef14x101 := runRef14x101

theorem grid : Lift.gate 196 13 19 frame split 37839
    (Carrier.stop 196 schedule gridRef14x101) = true := by decide +kernel

theorem entered : Lift.Entry rule 37839 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-14,32,31⟩ 195 19 37839
    (Carrier.stop 196 schedule gridRef14x101) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37839 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37839 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 136, 137, 142, 146, 149, 151, 154, 157, 160, 161, 164, 167, 168, 169, 170, 173, 174, 175, 178, 180, 181, 182, 183, 188, 189, 192, 194]

theorem transferred : RawEntry witness split 37839 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37839 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37839 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37839) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37839+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37839) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37839 frame ∧
      Highway (fun i => orbit v (37839+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x101
