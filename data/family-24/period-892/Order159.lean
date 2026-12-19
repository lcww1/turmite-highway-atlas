import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder159 190 0xb00c00000000000100200000100200300400500600000100200300400000000000000000100000100200300400500600700000000100200000000100000000100200300000100000100200300400000100200000100000000000000000100200300400500000000100000100000100000100000100000000000000000100000000100000100200000000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 11066
#last_grid gridOrder159 runOrder159

namespace Order159
def rule := Lift.literal 189 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 175, 182, 185, 186, 187]
def split : Second.Split 10 := ⟨1,5,5,6,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00c00000000000100200000100200300400500600000100200300400000000000000000100000100200300400500600700000000100200000000100000000100200300000100000100200300400000100200000100000000000000000100200300400500000000100000100000100000100000100000000000000000100000000100000100200000000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 175, 182, 185, 186, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=189) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 175, 182, 185, 186, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 11066 (start 23) gridOrder159 := runOrder159

theorem grid : Lift.gate 190 16 23 frame split 63888
    (Carrier.stop 190 schedule gridOrder159) = true := by decide +kernel

theorem entered : Lift.Entry rule 63888 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,41,40⟩ 189 23 63888
    (Carrier.stop 190 schedule gridOrder159) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63888 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63888 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 175, 182, 185, 186, 187]

theorem transferred : RawEntry witness split 63888 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63888 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63888 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63888) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63888+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63888) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63888 frame ∧
      Highway (fun i => orbit v (63888+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order159
