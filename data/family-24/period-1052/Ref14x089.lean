import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x089 161 0xd00000000000100200000000000100000100000000100200000100000100200300400000100200300400000100000000000000000000100000100000100200000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 3971
#last_grid gridRef14x089 runRef14x089

namespace Ref14x089
def rule := Lift.literal 160 [12, 26, 40, 54, 68, 82, 83, 84, 85, 90, 91, 94, 97, 98, 100, 101, 102, 103, 104, 110, 112, 114, 116, 117, 118, 121, 123, 125, 126, 127, 128, 129, 130, 132, 137, 142, 144, 147, 148, 150, 152, 153, 154, 157, 158, 159]
def split : Second.Split 12 := ⟨9,4,1,0,6,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xd00000000000100200000000000100000100000000100200000100000100200300400000100200300400000100000000000000000000100000100000100200000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 85, 90, 91, 94, 97, 98, 100, 101, 102, 103, 104, 110, 112, 114, 116, 117, 118, 121, 123, 125, 126, 127, 128, 129, 130, 132, 137, 142, 144, 147, 148, 150, 152, 153, 154, 157, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=160) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 85, 90, 91, 94, 97, 98, 100, 101, 102, 103, 104, 110, 112, 114, 116, 117, 118, 121, 123, 125, 126, 127, 128, 129, 130, 132, 137, 142, 144, 147, 148, 150, 152, 153, 154, 157, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 3971 (start 25) gridRef14x089 := runRef14x089

theorem grid : Lift.gate 161 13 25 frame split 38143
    (Carrier.stop 161 schedule gridRef14x089) = true := by decide +kernel

theorem entered : Lift.Entry rule 38143 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,32,36⟩ 160 25 38143
    (Carrier.stop 161 schedule gridRef14x089) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38143 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38143 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [12, 26, 40, 54, 68, 82, 83, 84, 85, 90, 91, 94, 97, 98, 100, 101, 102, 103, 104, 110, 112, 114, 116, 117, 118, 121, 123, 125, 126, 127, 128, 129, 130, 132, 137, 142, 144, 147, 148, 150, 152, 153, 154, 157, 158, 159]

theorem transferred : RawEntry witness split 38143 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38143 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38143 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38143) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38143+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38143) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38143 frame ∧
      Highway (fun i => orbit v (38143+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x089
