import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x535 228 0xd00000100200300400500600000100200300400000100000000100000100200300400500600000000000000100200300000000000100200300000100200300400500600000000000000000100000100000000000000000000100200000000000100000100200000000000000100200300400500000000000100000000000000100200300000000100000000100000000100000100200300400500000000000000100000000100000000000000100200300400500000000100000000000000100200300400500000000000100200300400500600000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 9478
#last_grid gridRef14x535 runRef14x535

namespace Ref14x535
def rule := Lift.literal 227 [12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 209, 211, 212, 214, 219, 226]
def split : Second.Split 12 := ⟨3,8,2,6,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-20),.south⟩
def schedule := 0xd00000100200300400500600000100200300400000100000000100000100200300400500600000000000000100200300000000000100200300000100200300400500600000000000000000100000100000000000000000000100200000000000100000100200000000000000100200300400500000000000100000000000000100200300000000100000000100000000100000100200300400500000000000000100000000100000000000000100200300400500000000100000000000000100200300400500000000000100200300400500600000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 209, 211, 212, 214, 219, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=227) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 209, 211, 212, 214, 219, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 9478 (start 21) gridRef14x535 := runRef14x535

theorem grid : Lift.gate 228 13 21 frame split 70653
    (Carrier.stop 228 schedule gridRef14x535) = true := by decide +kernel

theorem entered : Lift.Entry rule 70653 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,31,51⟩ 227 21 70653
    (Carrier.stop 228 schedule gridRef14x535) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70653 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70653 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 209, 211, 212, 214, 219, 226]

theorem transferred : RawEntry witness split 70653 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70653 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70653 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=70653) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70653+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=70653) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70653 frame ∧
      Highway (fun i => orbit v (70653+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x535
