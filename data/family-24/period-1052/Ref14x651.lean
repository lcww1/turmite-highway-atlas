import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x651 174 0xd00000000100200300400000000000000000100200000100000000000100200300000100200000000000000100000100000000100200300400500600700800900000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 5882
#last_grid gridRef14x651 runRef14x651

namespace Ref14x651
def rule := Lift.literal 173 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 162, 163, 164, 165, 166, 171, 172]
def split : Second.Split 12 := ⟨4,6,1,5,4,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-19),.east⟩
def schedule := 0xd00000000100200300400000000000000000100200000100000000000100200300000100200000000000000100000100000000100200300400500600700800900000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 162, 163, 164, 165, 166, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=173) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 162, 163, 164, 165, 166, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 5882 (start 19) gridRef14x651 := runRef14x651

theorem grid : Lift.gate 174 15 19 frame split 54978
    (Carrier.stop 174 schedule gridRef14x651) = true := by decide +kernel

theorem entered : Lift.Entry rule 54978 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,39,40⟩ 173 19 54978
    (Carrier.stop 174 schedule gridRef14x651) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54978 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54978 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 162, 163, 164, 165, 166, 171, 172]

theorem transferred : RawEntry witness split 54978 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54978 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54978 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=54978) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54978+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=54978) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54978 frame ∧
      Highway (fun i => orbit v (54978+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x651
