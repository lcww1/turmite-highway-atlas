import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder117 203 0xb00c00000100000100200300000100200300000000000100000100200300400000100200300000100200000100200300400000000000100200000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 12470
#last_grid gridOrder117 runOrder117

namespace Order117
def rule := Lift.literal 202 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 167, 168, 169, 174, 177, 181, 186, 188, 189, 190, 194, 198, 200]
def split : Second.Split 10 := ⟨6,7,3,1,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-15),.east⟩
def schedule := 0xb00c00000100000100200300000100200300000000000100000100200300400000100200300000100200000100200300400000000000100200000100200000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 167, 168, 169, 174, 177, 181, 186, 188, 189, 190, 194, 198, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=202) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 167, 168, 169, 174, 177, 181, 186, 188, 189, 190, 194, 198, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 12470 (start 20) gridOrder117 := runOrder117

theorem grid : Lift.gate 203 20 20 frame split 82098
    (Carrier.stop 203 schedule gridOrder117) = true := by decide +kernel

theorem entered : Lift.Entry rule 82098 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-23,41,47⟩ 202 20 82098
    (Carrier.stop 203 schedule gridOrder117) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82098 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82098 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 164, 167, 168, 169, 174, 177, 181, 186, 188, 189, 190, 194, 198, 200]

theorem transferred : RawEntry witness split 82098 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82098 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82098 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=82098) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82098+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=82098) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82098 frame ∧
      Highway (fun i => orbit v (82098+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order117
