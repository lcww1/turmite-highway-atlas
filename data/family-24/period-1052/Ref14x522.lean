import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x522 169 0xd00000000100000100200000000100000100200000000100000000000000100200300000100000100200300400500600700000100200000100200300400500000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 3896
#last_grid gridRef14x522 runRef14x522

namespace Ref14x522
def rule := Lift.literal 168 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 135, 143, 145, 149, 150, 151, 152, 154, 155, 158, 160, 161, 164, 166, 167]
def split : Second.Split 12 := ⟨6,3,10,3,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xd00000000100000100200000000100000100200000000100000000000000100200300000100000100200300400500600700000100200000100200300400500000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 135, 143, 145, 149, 150, 151, 152, 154, 155, 158, 160, 161, 164, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=168) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 135, 143, 145, 149, 150, 151, 152, 154, 155, 158, 160, 161, 164, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 3896 (start 19) gridRef14x522 := runRef14x522

theorem grid : Lift.gate 169 13 19 frame split 31377
    (Carrier.stop 169 schedule gridRef14x522) = true := by decide +kernel

theorem entered : Lift.Entry rule 31377 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,28,31⟩ 168 19 31377
    (Carrier.stop 169 schedule gridRef14x522) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31377 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31377 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 132, 135, 143, 145, 149, 150, 151, 152, 154, 155, 158, 160, 161, 164, 166, 167]

theorem transferred : RawEntry witness split 31377 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31377 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31377 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31377) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31377+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31377) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31377 frame ∧
      Highway (fun i => orbit v (31377+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x522
