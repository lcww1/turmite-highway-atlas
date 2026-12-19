import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x323 198 0xd00000000000000100000100200300400500000000100200300000000100200000100200000100200000100000100000100000000100200300400000000100000000100000000100200000000000000000000000100200000000100200300400000000100200000000000100000000000100200300400500600000000000000100200300400500000100200000100200000000000100000100200300000100000100000100200300000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 9880
#last_grid gridRef14x323 runRef14x323

namespace Ref14x323
def rule := Lift.literal 197 [12, 26, 40, 54, 68, 82, 85, 89, 91, 93, 97, 99, 100, 101, 104, 107, 113, 114, 115, 116, 123, 124, 125, 127, 128, 129, 132, 133, 138, 139, 142, 143, 144, 145, 146, 147, 148, 151, 152, 154, 155, 157, 158, 163, 164, 166, 168, 170, 173, 176, 179, 180, 184, 185, 191, 193, 194, 195, 196]
def split : Second.Split 12 := ⟨2,2,11,7,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,11),.east⟩
def schedule := 0xd00000000000000100000100200300400500000000100200300000000100200000100200000100200000100000100000100000000100200300400000000100000000100000000100200000000000000000000000100200000000100200300400000000100200000000000100000000000100200300400500600000000000000100200300400500000100200000100200000000000100000100200300000100000100000100200300000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[12, 26, 40, 54, 68, 82, 85, 89, 91, 93, 97, 99, 100, 101, 104, 107, 113, 114, 115, 116, 123, 124, 125, 127, 128, 129, 132, 133, 138, 139, 142, 143, 144, 145, 146, 147, 148, 151, 152, 154, 155, 157, 158, 163, 164, 166, 168, 170, 173, 176, 179, 180, 184, 185, 191, 193, 194, 195, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=197) (rs:=[12, 26, 40, 54, 68, 82, 85, 89, 91, 93, 97, 99, 100, 101, 104, 107, 113, 114, 115, 116, 123, 124, 125, 127, 128, 129, 132, 133, 138, 139, 142, 143, 144, 145, 146, 147, 148, 151, 152, 154, 155, 157, 158, 163, 164, 166, 168, 170, 173, 176, 179, 180, 184, 185, 191, 193, 194, 195, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 9880 (start 28) gridRef14x323 := runRef14x323

theorem grid : Lift.gate 198 52 28 frame split 87694
    (Carrier.stop 198 schedule gridRef14x323) = true := by decide +kernel

theorem entered : Lift.Entry rule 87694 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-29,43,54⟩ 197 28 87694
    (Carrier.stop 198 schedule gridRef14x323) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87694 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87694 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 82, 85, 89, 91, 93, 97, 99, 100, 101, 104, 107, 113, 114, 115, 116, 123, 124, 125, 127, 128, 129, 132, 133, 138, 139, 142, 143, 144, 145, 146, 147, 148, 151, 152, 154, 155, 157, 158, 163, 164, 166, 168, 170, 173, 176, 179, 180, 184, 185, 191, 193, 194, 195, 196]

theorem transferred : RawEntry witness split 87694 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87694 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87694 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87694) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87694+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87694) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87694 frame ∧
      Highway (fun i => orbit v (87694+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x323
