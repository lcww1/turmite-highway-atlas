import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x159 231 0xd00e00000000100200300400500000000100200300400000100000000000000000100000100200000000100200000000100200000100200300000000000100200000000000000100000000000100000000100200000100200300000000100000100200000000000100200000000000100000100200000100200000000000100200000100200300400000000100200000000000100000100200300000000100000000000100200300400500000100000100000100200300000000000100200300400000000000000100200300000100000000100200000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 35 "" 16384 18145
#last_grid gridRef14x159 runRef14x159

namespace Ref14x159
def rule := Lift.literal 230 [12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 191, 192, 196, 199, 200, 203, 204, 207, 209, 210, 211, 212, 213, 215, 220, 221, 227, 228]
def split : Second.Split 12 := ⟨8,9,9,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-23),.south⟩
def schedule := 0xd00e00000000100200300400500000000100200300400000100000000000000000100000100200000000100200000000100200000100200300000000000100200000000000000100000000000100000000100200000100200300000000100000100200000000000100200000000000100000100200000100200000000000100200000100200300400000000100200000000000100000100200300000000100000000000100200300400500000100000100000100200300000000000100200300400000000000000100200300000100000000100200000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 191, 192, 196, 199, 200, 203, 204, 207, 209, 210, 211, 212, 213, 215, 220, 221, 227, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=230) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 191, 192, 196, 199, 200, 203, 204, 207, 209, 210, 211, 212, 213, 215, 220, 221, 227, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 18145 (start 35) gridRef14x159 := runRef14x159

theorem grid : Lift.gate 231 13 35 frame split 128259
    (Carrier.stop 231 schedule gridRef14x159) = true := by decide +kernel

theorem entered : Lift.Entry rule 128259 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-24,49,55⟩ 230 35 128259
    (Carrier.stop 231 schedule gridRef14x159) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 128259 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 128259 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [12, 26, 40, 54, 68, 82, 83, 84, 86, 88, 91, 92, 94, 98, 99, 100, 101, 106, 107, 108, 112, 114, 116, 122, 123, 124, 126, 127, 131, 133, 134, 135, 138, 139, 144, 147, 148, 149, 152, 155, 157, 158, 159, 162, 163, 164, 167, 169, 170, 174, 177, 178, 180, 181, 182, 184, 185, 186, 187, 190, 191, 192, 196, 199, 200, 203, 204, 207, 209, 210, 211, 212, 213, 215, 220, 221, 227, 228]

theorem transferred : RawEntry witness split 128259 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 128259 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 128259 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=128259) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (128259+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=128259) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 128259 frame ∧
      Highway (fun i => orbit v (128259+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x159
