import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x009 213 0xd00e00f01000000000000100200300000000000100000000100000100200300000100000000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 10467
#last_grid gridRef14x009 runRef14x009

namespace Ref14x009
def rule := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 189, 191, 195, 197, 198, 200, 201, 202, 206, 207, 208]
def split : Second.Split 12 := ⟨0,0,9,9,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00f01000000000000100200300000000000100000000100000100200300000100000000100200300000100000100200300400500000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 189, 191, 195, 197, 198, 200, 201, 202, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 189, 191, 195, 197, 198, 200, 201, 202, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 10467 (start 19) gridRef14x009 := runRef14x009

theorem grid : Lift.gate 213 18 19 frame split 97722
    (Carrier.stop 213 schedule gridRef14x009) = true := by decide +kernel

theorem entered : Lift.Entry rule 97722 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-31,42,51⟩ 212 19 97722
    (Carrier.stop 213 schedule gridRef14x009) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97722 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97722 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 182, 184, 188, 189, 191, 195, 197, 198, 200, 201, 202, 206, 207, 208]

theorem transferred : RawEntry witness split 97722 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97722 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97722 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=97722) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97722+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=97722) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97722 frame ∧
      Highway (fun i => orbit v (97722+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x009
