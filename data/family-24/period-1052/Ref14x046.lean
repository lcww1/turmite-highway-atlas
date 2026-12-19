import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x046 206 0xd00e00000000000000000000100000000100200300400000000000000000100200000100000000000000100000000100000100000100200300400000100200000000000000000100200000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 6251
#last_grid gridRef14x046 runRef14x046

namespace Ref14x046
def rule := Lift.literal 205 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 159, 160, 161, 162, 163, 166, 171, 173, 175, 176, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 195, 196, 198, 199, 200, 201, 202, 203]
def split : Second.Split 12 := ⟨0,3,7,9,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00000000000000000000100000000100200300400000000000000000100200000100000000000000100000000100000100000100200300400000100200000000000000000100200000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 159, 160, 161, 162, 163, 166, 171, 173, 175, 176, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 195, 196, 198, 199, 200, 201, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 159, 160, 161, 162, 163, 166, 171, 173, 175, 176, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 195, 196, 198, 199, 200, 201, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 6251 (start 16) gridRef14x046 := runRef14x046

theorem grid : Lift.gate 206 13 16 frame split 46231
    (Carrier.stop 206 schedule gridRef14x046) = true := by decide +kernel

theorem entered : Lift.Entry rule 46231 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,36,31⟩ 205 16 46231
    (Carrier.stop 206 schedule gridRef14x046) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46231 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46231 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 159, 160, 161, 162, 163, 166, 171, 173, 175, 176, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 195, 196, 198, 199, 200, 201, 202, 203]

theorem transferred : RawEntry witness split 46231 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46231 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46231 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=46231) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46231+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=46231) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46231 frame ∧
      Highway (fun i => orbit v (46231+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x046
