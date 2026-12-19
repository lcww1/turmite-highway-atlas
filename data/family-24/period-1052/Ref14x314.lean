import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x314 206 0xd00000100200300000000100200300400000000000100200300400000100200000100000000000000100000100200300000100200000100000000100200000100000000100000100000100200000100000000000100000000100200300000100200300400500600000000000100200000100000100200000100200300400500000000100000100000100000100000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 9010
#last_grid gridRef14x314 runRef14x314

namespace Ref14x314
def rule := Lift.literal 205 [12, 26, 40, 54, 68, 82, 83, 89, 90, 93, 94, 96, 100, 101, 102, 104, 107, 110, 111, 113, 115, 117, 119, 120, 126, 129, 131, 134, 135, 136, 143, 147, 148, 150, 151, 152, 154, 157, 159, 161, 162, 164, 167, 168, 170, 173, 177, 179, 180, 181, 182, 184, 187, 192, 193, 194, 199, 200, 204]
def split : Second.Split 12 := ⟨2,2,2,7,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,-22),.south⟩
def schedule := 0xd00000100200300000000100200300400000000000100200300400000100200000100000000000000100000100200300000100200000100000000100200000100000000100000100000100200000100000000000100000000100200300000100200300400500600000000000100200000100000100200000100200300400500000000100000100000100000100000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[12, 26, 40, 54, 68, 82, 83, 89, 90, 93, 94, 96, 100, 101, 102, 104, 107, 110, 111, 113, 115, 117, 119, 120, 126, 129, 131, 134, 135, 136, 143, 147, 148, 150, 151, 152, 154, 157, 159, 161, 162, 164, 167, 168, 170, 173, 177, 179, 180, 181, 182, 184, 187, 192, 193, 194, 199, 200, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=205) (rs:=[12, 26, 40, 54, 68, 82, 83, 89, 90, 93, 94, 96, 100, 101, 102, 104, 107, 110, 111, 113, 115, 117, 119, 120, 126, 129, 131, 134, 135, 136, 143, 147, 148, 150, 151, 152, 154, 157, 159, 161, 162, 164, 167, 168, 170, 173, 177, 179, 180, 181, 182, 184, 187, 192, 193, 194, 199, 200, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 9010 (start 22) gridRef14x314 := runRef14x314

theorem grid : Lift.gate 206 13 22 frame split 72129
    (Carrier.stop 206 schedule gridRef14x314) = true := by decide +kernel

theorem entered : Lift.Entry rule 72129 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-23,39,49⟩ 205 22 72129
    (Carrier.stop 206 schedule gridRef14x314) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72129 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72129 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [12, 26, 40, 54, 68, 82, 83, 89, 90, 93, 94, 96, 100, 101, 102, 104, 107, 110, 111, 113, 115, 117, 119, 120, 126, 129, 131, 134, 135, 136, 143, 147, 148, 150, 151, 152, 154, 157, 159, 161, 162, 164, 167, 168, 170, 173, 177, 179, 180, 181, 182, 184, 187, 192, 193, 194, 199, 200, 204]

theorem transferred : RawEntry witness split 72129 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72129 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72129 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=72129) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72129+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=72129) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72129 frame ∧
      Highway (fun i => orbit v (72129+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x314
