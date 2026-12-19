import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x191 239 0xd00e00f01000000100200300400500600700800900a00b00c00000100000000100200300000100000000100000100200000100000000100000100200000100000000000100000000000100200000000100000100000100200000100200300400500600000100000000100200000100200000000100200300400000000100000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 10606
#last_grid gridRef14x191 runRef14x191

namespace Ref14x191
def rule := Lift.literal 238 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 156, 157, 162, 163, 166, 169, 170, 172, 179, 182, 184, 186, 187, 190, 191, 192, 194, 195, 196, 198, 201, 203, 204, 206, 209, 211, 212, 214, 218, 219, 221, 234]
def split : Second.Split 12 := ⟨1,3,9,8,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00f01000000100200300400500600700800900a00b00c00000100000000100200300000100000000100000100200000100000000100000100200000100000000000100000000000100200000000100000100000100200000100200300400500600000100000000100200000100200000000100200300400000000100000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 156, 157, 162, 163, 166, 169, 170, 172, 179, 182, 184, 186, 187, 190, 191, 192, 194, 195, 196, 198, 201, 203, 204, 206, 209, 211, 212, 214, 218, 219, 221, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=238) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 156, 157, 162, 163, 166, 169, 170, 172, 179, 182, 184, 186, 187, 190, 191, 192, 194, 195, 196, 198, 201, 203, 204, 206, 209, 211, 212, 214, 218, 219, 221, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 10606 (start 20) gridRef14x191 := runRef14x191

theorem grid : Lift.gate 239 15 20 frame split 75757
    (Carrier.stop 239 schedule gridRef14x191) = true := by decide +kernel

theorem entered : Lift.Entry rule 75757 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,48,39⟩ 238 20 75757
    (Carrier.stop 239 schedule gridRef14x191) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75757 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75757 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 156, 157, 162, 163, 166, 169, 170, 172, 179, 182, 184, 186, 187, 190, 191, 192, 194, 195, 196, 198, 201, 203, 204, 206, 209, 211, 212, 214, 218, 219, 221]

theorem transferred : RawEntry witness split 75757 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75757 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75757 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75757) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75757+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75757) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75757 frame ∧
      Highway (fun i => orbit v (75757+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x191
