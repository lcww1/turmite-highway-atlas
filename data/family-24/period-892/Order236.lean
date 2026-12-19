import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder236 217 0xb00000100000100200000000000000100000100000000100200000000000000100000100200300000000000000000100200300000000100200000100200000100200300400000100000000000100200300400000100200300400000000100000000100200000000000000100200000000100000100000000000100200000000100000100000100000100200000100000000100000100200300000000000100000000000100200000000100000100200300000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 21212
#last_grid gridOrder236 runOrder236

namespace Order236
def rule := Lift.literal 216 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 194, 196, 197, 198, 199, 202, 203, 205, 207, 208, 209, 210, 213, 215]
def split : Second.Split 10 := ⟨5,5,5,2,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00000100000100200000000000000100000100000000100200000000000000100000100200300000000000000000100200300000000100200000100200000100200300400000100000000000100200300400000100200300400000000100000000100200000000000000100200000000100000100000000000100200000000100000100000100000100200000100000000100000100200300000000000100000000000100200000000100000100200300000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 194, 196, 197, 198, 199, 202, 203, 205, 207, 208, 209, 210, 213, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=216) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 194, 196, 197, 198, 199, 202, 203, 205, 207, 208, 209, 210, 213, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 21212 (start 27) gridOrder236 := runOrder236

theorem grid : Lift.gate 217 18 27 frame split 103640
    (Carrier.stop 217 schedule gridOrder236) = true := by decide +kernel

theorem entered : Lift.Entry rule 103640 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-20,52,43⟩ 216 27 103640
    (Carrier.stop 217 schedule gridOrder236) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103640 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103640 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 102, 104, 105, 108, 109, 110, 112, 113, 114, 118, 120, 121, 123, 126, 128, 130, 132, 133, 136, 137, 138, 140, 142, 143, 146, 147, 148, 149, 152, 153, 155, 156, 161, 166, 167, 168, 170, 175, 178, 181, 182, 186, 187, 188, 189, 190, 194, 196, 197, 198, 199, 202, 203, 205, 207, 208, 209, 210, 213, 215]

theorem transferred : RawEntry witness split 103640 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103640 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103640 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=103640) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103640+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=103640) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103640 frame ∧
      Highway (fun i => orbit v (103640+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order236
