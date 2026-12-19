import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x293 219 0xe00000100000100000100200300000000000000000000000000000100200000000000100000100000000100000000000000000100000100200000000000100000000100000100200300400500000100000000000000000000100200300000000100000000100200000100000000000100000100200300000000000000000100000100000100000100000100000100200300400000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 31 "" 16384 11751
#last_grid gridRef15x293 runRef15x293

namespace Ref15x293
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 97, 98, 99, 101, 102, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 125, 127, 129, 131, 133, 135, 136, 137, 138, 139, 143, 145, 146, 147, 149, 152, 153, 155, 156, 160, 161, 162, 163, 164, 165, 167, 173, 175, 176, 178, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 196, 197, 198, 201, 202, 203, 204, 205, 206, 207, 208, 209, 213, 215, 217]
def split : Second.Split 13 := ⟨9,3,0,1,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,17),.west⟩
def schedule := 0xe00000100000100000100200300000000000000000000000000000100200000000000100000100000000100000000000000000100000100200000000000100000000100000100200300400500000100000000000000000000100200300000000100000000100200000100000000000100000100200300000000000000000100000100000100000100000100000100200300400000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 97, 98, 99, 101, 102, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 125, 127, 129, 131, 133, 135, 136, 137, 138, 139, 143, 145, 146, 147, 149, 152, 153, 155, 156, 160, 161, 162, 163, 164, 165, 167, 173, 175, 176, 178, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 196, 197, 198, 201, 202, 203, 204, 205, 206, 207, 208, 209, 213, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 97, 98, 99, 101, 102, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 125, 127, 129, 131, 133, 135, 136, 137, 138, 139, 143, 145, 146, 147, 149, 152, 153, 155, 156, 160, 161, 162, 163, 164, 165, 167, 173, 175, 176, 178, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 196, 197, 198, 201, 202, 203, 204, 205, 206, 207, 208, 209, 213, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 11751 (start 31) gridRef15x293 := runRef15x293

theorem grid : Lift.gate 219 15 31 frame split 83010
    (Carrier.stop 219 schedule gridRef15x293) = true := by decide +kernel

theorem entered : Lift.Entry rule 83010 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-21,47,42⟩ 218 31 83010
    (Carrier.stop 219 schedule gridRef15x293) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83010 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83010 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 97, 98, 99, 101, 102, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 125, 127, 129, 131, 133, 135, 136, 137, 138, 139, 143, 145, 146, 147, 149, 152, 153, 155, 156, 160, 161, 162, 163, 164, 165, 167, 173, 175, 176, 178, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 196, 197, 198, 201, 202, 203, 204, 205, 206, 207, 208, 209, 213, 215, 217]

theorem transferred : RawEntry witness split 83010 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83010 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83010 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83010) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83010+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83010) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83010 frame ∧
      Highway (fun i => orbit v (83010+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x293
