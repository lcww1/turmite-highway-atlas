import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x172 208 0xe00000000100000100200000000000000000100000000100000100000000000100000000100200000000000100200300400500600700000100200300400000000100200300400000100200300400000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 14232
#last_grid gridRef15x172 runRef15x172

namespace Ref15x172
def rule := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 165, 166, 171, 179, 180, 181, 184, 185, 187, 188, 189, 191, 193, 194, 196, 197, 198, 199, 200, 203, 205, 206]
def split : Second.Split 13 := ⟨9,11,9,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00000000100000100200000000000000000100000000100000100000000000100000000100200000000000100200300400500600700000100200300400000000100200300400000100200300400000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 165, 166, 171, 179, 180, 181, 184, 185, 187, 188, 189, 191, 193, 194, 196, 197, 198, 199, 200, 203, 205, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 165, 166, 171, 179, 180, 181, 184, 185, 187, 188, 189, 191, 193, 194, 196, 197, 198, 199, 200, 203, 205, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 14232 (start 16) gridRef15x172 := runRef15x172

theorem grid : Lift.gate 208 17 16 frame split 108737
    (Carrier.stop 208 schedule gridRef15x172) = true := by decide +kernel

theorem entered : Lift.Entry rule 108737 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-21,52,52⟩ 207 16 108737
    (Carrier.stop 208 schedule gridRef15x172) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 108737 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 108737 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 165, 166, 171, 179, 180, 181, 184, 185, 187, 188, 189, 191, 193, 194, 196, 197, 198, 199, 200, 203, 205, 206]

theorem transferred : RawEntry witness split 108737 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 108737 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 108737 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=108737) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (108737+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=108737) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 108737 frame ∧
      Highway (fun i => orbit v (108737+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x172
