import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x077 233 0xd00e00f00000100000100000100200300000000100200300400000100000100000000000100200000000000100000100200000000100000000100200300400000000100200000100200300400500000100000100000100200000000000100200000000000100200300000100000000000100200000000000000100200300000100000100200300000100200000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01001101200000000000000100000000100000000100200300000000100200300400500000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 18418
#last_grid gridRef14x077 runRef14x077

namespace Ref14x077
def rule := Lift.literal 232 [12, 26, 40, 54, 68, 81, 82, 84, 90, 91, 95, 96, 98, 99, 101, 102, 103, 104, 123, 136, 137, 138, 139, 142, 146, 148, 152, 153, 154, 155, 158, 159, 160, 162, 166, 167, 168, 171, 172, 173, 176, 178, 180, 186, 189, 190, 195, 196, 198, 199, 202, 204, 205, 206, 209, 210, 211, 213, 215, 220, 221, 225, 227, 229]
def split : Second.Split 12 := ⟨0,5,12,9,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,16),.west⟩
def schedule := 0xd00e00f00000100000100000100200300000000100200300400000100000100000000000100200000000000100000100200000000100000000100200300400000000100200000100200300400500000100000100000100200000000000100200000000000100200300000100000000000100200000000000000100200300000100000100200300000100200000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01001101200000000000000100000000100000000100200300000000100200300400500000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 90, 91, 95, 96, 98, 99, 101, 102, 103, 104, 123, 136, 137, 138, 139, 142, 146, 148, 152, 153, 154, 155, 158, 159, 160, 162, 166, 167, 168, 171, 172, 173, 176, 178, 180, 186, 189, 190, 195, 196, 198, 199, 202, 204, 205, 206, 209, 210, 211, 213, 215, 220, 221, 225, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 90, 91, 95, 96, 98, 99, 101, 102, 103, 104, 123, 136, 137, 138, 139, 142, 146, 148, 152, 153, 154, 155, 158, 159, 160, 162, 166, 167, 168, 171, 172, 173, 176, 178, 180, 186, 189, 190, 195, 196, 198, 199, 202, 204, 205, 206, 209, 210, 211, 213, 215, 220, 221, 225, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 18418 (start 15) gridRef14x077 := runRef14x077

theorem grid : Lift.gate 233 17 15 frame split 144736
    (Carrier.stop 233 schedule gridRef14x077) = true := by decide +kernel

theorem entered : Lift.Entry rule 144736 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-38,49,60⟩ 232 15 144736
    (Carrier.stop 233 schedule gridRef14x077) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 144736 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 144736 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [12, 26, 40, 54, 68, 81, 82, 84, 90, 91, 95, 96, 98, 99, 101, 102, 103, 104, 123, 136, 137, 138, 139, 142, 146, 148, 152, 153, 154, 155, 158, 159, 160, 162, 166, 167, 168, 171, 172, 173, 176, 178, 180, 186, 189, 190, 195, 196, 198, 199, 202, 204, 205, 206, 209, 210, 211, 213, 215, 220, 221, 225, 227, 229]

theorem transferred : RawEntry witness split 144736 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 144736 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 144736 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=144736) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (144736+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=144736) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 144736 frame ∧
      Highway (fun i => orbit v (144736+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x077
