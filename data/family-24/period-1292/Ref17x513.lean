import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x513 221 0x1001101201301401501600000100200300400500600700800900a00b00c00d00e00f00000100000000100200000000100200300000100000000000000100200000100200000100200300400500600000000000100000000000100200000100200000000100000100000000000100200000000000000000100000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 10535
#last_grid gridRef17x513 runRef17x513

namespace Ref17x513
def rule := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 155, 156, 159, 162, 163, 164, 166, 167, 168, 175, 178, 181, 182, 183, 184, 186, 190, 191, 194, 195, 197, 213]
def split : Second.Split 15 := ⟨2,4,1,10,9,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0x1001101201301401501600000100200300400500600700800900a00b00c00d00e00f00000100000000100200000000100200300000100000000000000100200000100200000100200300400500600000000000100000000000100200000100200000000100000100000000000100200000000000000000100000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 155, 156, 159, 162, 163, 164, 166, 167, 168, 175, 178, 181, 182, 183, 184, 186, 190, 191, 194, 195, 197, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 155, 156, 159, 162, 163, 164, 166, 167, 168, 175, 178, 181, 182, 183, 184, 186, 190, 191, 194, 195, 197, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 10535 (start 25) gridRef17x513 := runRef17x513

theorem grid : Lift.gate 221 18 25 frame split 78347
    (Carrier.stop 221 schedule gridRef17x513) = true := by decide +kernel

theorem entered : Lift.Entry rule 78347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,39,39⟩ 220 25 78347
    (Carrier.stop 221 schedule gridRef17x513) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78347 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 139, 140, 142, 143, 144, 145, 146, 149, 150, 151, 153, 155, 156, 159, 162, 163, 164, 166, 167, 168, 175, 178, 181, 182, 183, 184, 186, 190, 191, 194, 195, 197]

theorem transferred : RawEntry witness split 78347 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78347 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=78347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78347+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=78347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78347 frame ∧
      Highway (fun i => orbit v (78347+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x513
