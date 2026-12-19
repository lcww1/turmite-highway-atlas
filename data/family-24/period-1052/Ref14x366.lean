import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x366 187 0xd00e00f01000000000000000000100200000000000100000000100200300000100200300000000000000000100200300400000000100000000000000000000000000000100200000000000000000100000000100200300400500000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 12848
#last_grid gridRef14x366 runRef14x366

namespace Ref14x366
def rule := Lift.literal 186 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 158, 159, 160, 161, 162, 166, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182]
def split : Second.Split 12 := ⟨2,6,2,7,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(39,-7),.east⟩
def schedule := 0xd00e00f01000000000000000000100200000000000100000000100200300000100200300000000000000000100200300400000000100000000000000000000000000000100200000000000000000100000000100200300400500000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 158, 159, 160, 161, 162, 166, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=186) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 158, 159, 160, 161, 162, 166, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 12848 (start 19) gridRef14x366 := runRef14x366

theorem grid : Lift.gate 187 34 19 frame split 106898
    (Carrier.stop 187 schedule gridRef14x366) = true := by decide +kernel

theorem entered : Lift.Entry rule 106898 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-29,61,51⟩ 186 19 106898
    (Carrier.stop 187 schedule gridRef14x366) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 106898 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 106898 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 158, 159, 160, 161, 162, 166, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182]

theorem transferred : RawEntry witness split 106898 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 106898 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 106898 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=106898) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (106898+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=106898) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 106898 frame ∧
      Highway (fun i => orbit v (106898+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x366
