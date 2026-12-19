import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder118 209 0xb00c00000000000100200000000100000000000100000100000100000100000000000000000000100000100200300000000000000000100200300000100000100200300400000000000100200000000100200300000100000000100200300000100000100000100200000000000000000000000000100000000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100000100000100200300400000000100200300000000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 10516
#last_grid gridOrder118 runOrder118

namespace Order118
def rule := Lift.literal 208 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 152, 156, 157, 160, 161, 162, 167, 169, 173, 174, 175, 176, 177, 181, 183, 184, 185, 186, 187, 188, 190, 192, 194, 196, 197, 198, 200, 201, 204, 205, 206]
def split : Second.Split 10 := ⟨1,1,8,6,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xb00c00000000000100200000000100000000000100000100000100000100000000000000000000100000100200300000000000000000100200300000100000100200300400000000000100200000000100200300000100000000100200300000100000100000100200000000000000000000000000100000000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100000100000100200300400000000100200300000000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 152, 156, 157, 160, 161, 162, 167, 169, 173, 174, 175, 176, 177, 181, 183, 184, 185, 186, 187, 188, 190, 192, 194, 196, 197, 198, 200, 201, 204, 205, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=208) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 152, 156, 157, 160, 161, 162, 167, 169, 173, 174, 175, 176, 177, 181, 183, 184, 185, 186, 187, 188, 190, 192, 194, 196, 197, 198, 200, 201, 204, 205, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 10516 (start 21) gridOrder118 := runOrder118

theorem grid : Lift.gate 209 21 21 frame split 63241
    (Carrier.stop 209 schedule gridOrder118) = true := by decide +kernel

theorem entered : Lift.Entry rule 63241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,43,41⟩ 208 21 63241
    (Carrier.stop 209 schedule gridOrder118) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63241 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63241 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 85, 86, 91, 93, 95, 98, 110, 122, 126, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 141, 143, 145, 149, 150, 152, 156, 157, 160, 161, 162, 167, 169, 173, 174, 175, 176, 177, 181, 183, 184, 185, 186, 187, 188, 190, 192, 194, 196, 197, 198, 200, 201, 204, 205, 206]

theorem transferred : RawEntry witness split 63241 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63241 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63241 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63241) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63241+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63241) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63241 frame ∧
      Highway (fun i => orbit v (63241+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order118
