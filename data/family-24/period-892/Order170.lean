import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder170 188 0xb00c00d00000000000000100000000100000100000000000000100000100200300000100200300000100200300400500600700800900000100200000100000000100200300400500600700000000000100200300000100200300000000000000000000000100200000100200000000100200000100000100200000000100000000000000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 30 "" 16384 12494
#last_grid gridOrder170 runOrder170

namespace Order170
def rule := Lift.literal 187 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 172, 173, 174, 176, 178, 179, 181, 182, 183, 184]
def split : Second.Split 10 := ⟨1,6,5,6,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00c00d00000000000000100000000100000100000000000000100000100200300000100200300000100200300400500600700800900000100200000100000000100200300400500600700000000000100200300000100200300000000000000000000000100200000100200000000100200000100000100200000000100000000000000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 172, 173, 174, 176, 178, 179, 181, 182, 183, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=187) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 172, 173, 174, 176, 178, 179, 181, 182, 183, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 12494 (start 30) gridOrder170 := runOrder170

theorem grid : Lift.gate 188 16 30 frame split 68256
    (Carrier.stop 188 schedule gridOrder170) = true := by decide +kernel

theorem entered : Lift.Entry rule 68256 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-16,51,37⟩ 187 30 68256
    (Carrier.stop 188 schedule gridOrder170) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68256 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68256 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 101, 102, 103, 105, 106, 109, 111, 114, 115, 118, 121, 122, 123, 124, 125, 126, 127, 131, 135, 136, 137, 145, 146, 148, 151, 161, 165, 169, 171, 172, 173, 174, 176, 178, 179, 181, 182, 183, 184]

theorem transferred : RawEntry witness split 68256 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68256 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68256 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=68256) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68256+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=68256) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68256 frame ∧
      Highway (fun i => orbit v (68256+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order170
