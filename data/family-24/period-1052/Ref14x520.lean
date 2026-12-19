import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x520 197 0xd00000000100200000000100200000000000000000000100000000000100200300000000100200300400500600700800000000100000000100200000000000000000000000000100000000100000000100200000000100000000000100000100200300000000100200300400000000100200300000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5050
#last_grid gridRef14x520 runRef14x520

namespace Ref14x520
def rule := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 123, 124, 129, 130, 134, 136, 137, 138, 140, 141, 144, 145, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 160, 161, 163, 164, 173, 174, 178, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 194, 195]
def split : Second.Split 12 := ⟨3,7,0,6,3,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00000000100200000000100200000000000000000000100000000000100200300000000100200300400500600700800000000100000000100200000000000000000000000000100000000100000000100200000000100000000000100000100200300000000100200300400000000100200300000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 123, 124, 129, 130, 134, 136, 137, 138, 140, 141, 144, 145, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 160, 161, 163, 164, 173, 174, 178, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=196) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 123, 124, 129, 130, 134, 136, 137, 138, 140, 141, 144, 145, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 160, 161, 163, 164, 173, 174, 178, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 5050 (start 16) gridRef14x520 := runRef14x520

theorem grid : Lift.gate 197 13 16 frame split 45529
    (Carrier.stop 197 schedule gridRef14x520) = true := by decide +kernel

theorem entered : Lift.Entry rule 45529 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-21,31,40⟩ 196 16 45529
    (Carrier.stop 197 schedule gridRef14x520) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45529 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45529 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 123, 124, 129, 130, 134, 136, 137, 138, 140, 141, 144, 145, 147, 148, 150, 151, 152, 153, 154, 155, 156, 157, 160, 161, 163, 164, 173, 174, 178, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 194, 195]

theorem transferred : RawEntry witness split 45529 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45529 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45529 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=45529) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45529+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=45529) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45529 frame ∧
      Highway (fun i => orbit v (45529+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x520
