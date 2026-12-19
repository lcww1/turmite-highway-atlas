import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x134 228 0xd00000100000100000000100200000000000100200300000100000100000000100000000000000100000100200300400000100200000100000000100200300000000000100200000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 20732
#last_grid gridRef14x134 runRef14x134

namespace Ref14x134
def rule := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 189, 190, 192, 195, 200, 202, 203, 204, 205, 207, 208, 210, 212, 216, 217, 218, 221, 222, 224, 226]
def split : Second.Split 12 := ⟨0,10,4,9,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-22),.south⟩
def schedule := 0xd00000100000100000000100200000000000100200300000100000100000000100000000000000100000100200300400000100200000100000000100200300000000000100200000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 189, 190, 192, 195, 200, 202, 203, 204, 205, 207, 208, 210, 212, 216, 217, 218, 221, 222, 224, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 189, 190, 192, 195, 200, 202, 203, 204, 205, 207, 208, 210, 212, 216, 217, 218, 221, 222, 224, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 20732 (start 23) gridRef14x134 := runRef14x134

theorem grid : Lift.gate 228 17 23 frame split 138657
    (Carrier.stop 228 schedule gridRef14x134) = true := by decide +kernel

theorem entered : Lift.Entry rule 138657 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-27,51,56⟩ 227 23 138657
    (Carrier.stop 228 schedule gridRef14x134) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 138657 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 138657 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 189, 190, 192, 195, 200, 202, 203, 204, 205, 207, 208, 210, 212, 216, 217, 218, 221, 222, 224, 226]

theorem transferred : RawEntry witness split 138657 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 138657 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 138657 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=138657) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (138657+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=138657) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 138657 frame ∧
      Highway (fun i => orbit v (138657+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x134
