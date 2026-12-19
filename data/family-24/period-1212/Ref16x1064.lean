import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1064 204 0xf00000100200000000100200300400500000000100200000000000100000000000100000100000000100000100000100000100200300400000100200000000000000000000100200000000100000100000000000000000100200300400500000100200000000000000100000100200300400500000100200000100200300000100000000000100000000000100000000000000000000000100200000000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 16 "" 16384 10857
#last_grid gridRef16x1064 runRef16x1064

namespace Ref16x1064
def rule := Lift.literal 203 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 171, 173, 175, 177, 178, 180, 182, 183, 184, 186, 187, 188, 191, 192, 198, 199, 202]
def split : Second.Split 14 := ⟨5,5,14,6,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-27),.south⟩
def schedule := 0xf00000100200000000100200300400500000000100200000000000100000000000100000100000000100000100000100000100200300400000100200000000000000000000100200000000100000100000000000000000100200300400500000100200000000000000100000100200300400500000100200000100200300000100000000000100000000000100000000000000000000000100200000000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 171, 173, 175, 177, 178, 180, 182, 183, 184, 186, 187, 188, 191, 192, 198, 199, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=203) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 171, 173, 175, 177, 178, 180, 182, 183, 184, 186, 187, 188, 191, 192, 198, 199, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 10857 (start 16) gridRef16x1064 := runRef16x1064

theorem grid : Lift.gate 204 15 16 frame split 91463
    (Carrier.stop 204 schedule gridRef16x1064) = true := by decide +kernel

theorem entered : Lift.Entry rule 91463 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-30,43,46⟩ 203 16 91463
    (Carrier.stop 204 schedule gridRef16x1064) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91463 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91463 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 171, 173, 175, 177, 178, 180, 182, 183, 184, 186, 187, 188, 191, 192, 198, 199, 202]

theorem transferred : RawEntry witness split 91463 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91463 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91463 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=91463) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91463+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=91463) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91463 frame ∧
      Highway (fun i => orbit v (91463+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1064
