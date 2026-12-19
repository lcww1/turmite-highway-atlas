import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder169 208 0xb00c00d00e00f00000100200000000100200300000100000000100000000100200000000000100000100200000000100200000100200000000000000100200000000100200300000000100000000000100000100000100200300000000000100000000100200000100200300400000100200300400500000000000000000000100200000000100200300000100000100000100200300400000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 11025
#last_grid gridOrder169 runOrder169

namespace Order169
def rule := Lift.literal 207 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 142, 143, 145, 146, 147, 151, 153, 155, 156, 157, 159, 160, 164, 165, 168, 169, 170, 171, 174, 177, 178, 181, 183, 184, 185, 188, 189, 191, 192, 194, 198, 199, 202]
def split : Second.Split 10 := ⟨1,6,4,6,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xb00c00d00e00f00000100200000000100200300000100000000100000000100200000000000100000100200000000100200000100200000000000000100200000000100200300000000100000000000100000100000100200300000000000100000000100200000100200300400000100200300400500000000000000000000100200000000100200300000100000100000100200300400000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 142, 143, 145, 146, 147, 151, 153, 155, 156, 157, 159, 160, 164, 165, 168, 169, 170, 171, 174, 177, 178, 181, 183, 184, 185, 188, 189, 191, 192, 194, 198, 199, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=207) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 142, 143, 145, 146, 147, 151, 153, 155, 156, 157, 159, 160, 164, 165, 168, 169, 170, 171, 174, 177, 178, 181, 183, 184, 185, 188, 189, 191, 192, 194, 198, 199, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 11025 (start 27) gridOrder169 := runOrder169

theorem grid : Lift.gate 208 14 27 frame split 67895
    (Carrier.stop 208 schedule gridOrder169) = true := by decide +kernel

theorem entered : Lift.Entry rule 67895 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-21,44,39⟩ 207 27 67895
    (Carrier.stop 208 schedule gridOrder169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67895 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67895 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 142, 143, 145, 146, 147, 151, 153, 155, 156, 157, 159, 160, 164, 165, 168, 169, 170, 171, 174, 177, 178, 181, 183, 184, 185, 188, 189, 191, 192, 194, 198, 199, 202]

theorem transferred : RawEntry witness split 67895 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67895 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67895 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67895) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67895+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67895) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67895 frame ∧
      Highway (fun i => orbit v (67895+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order169
