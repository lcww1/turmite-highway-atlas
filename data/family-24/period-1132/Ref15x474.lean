import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x474 221 0xe00000000100000000000000100200000000000100200300000000000000000000100000100000000100000100200300000100000000100000000000000000100200300000100000100200300400500600700000100200300000000100200000000000100200300000100000000000100000000100000000000000100200000100200300000000000100200000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 8938
#last_grid gridRef15x474 runRef15x474

namespace Ref15x474
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 136, 139, 140, 141, 142, 144, 145, 147, 148, 149, 151, 155, 156, 157, 160, 161, 165, 173, 175, 179, 180, 181, 182, 183, 185, 186, 188, 192, 194, 195, 197, 199, 200, 201, 202, 203, 204, 208, 209, 210, 213, 214, 215, 216, 218, 219]
def split : Second.Split 13 := ⟨8,2,1,2,9,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00000000100000000000000100200000000000100200300000000000000000000100000100000000100000100200300000100000000100000000000000000100200300000100000100200300400500600700000100200300000000100200000000000100200300000100000000000100000000100000000000000100200000100200300000000000100200000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 136, 139, 140, 141, 142, 144, 145, 147, 148, 149, 151, 155, 156, 157, 160, 161, 165, 173, 175, 179, 180, 181, 182, 183, 185, 186, 188, 192, 194, 195, 197, 199, 200, 201, 202, 203, 204, 208, 209, 210, 213, 214, 215, 216, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 136, 139, 140, 141, 142, 144, 145, 147, 148, 149, 151, 155, 156, 157, 160, 161, 165, 173, 175, 179, 180, 181, 182, 183, 185, 186, 188, 192, 194, 195, 197, 199, 200, 201, 202, 203, 204, 208, 209, 210, 213, 214, 215, 216, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 8938 (start 17) gridRef15x474 := runRef15x474

theorem grid : Lift.gate 221 13 17 frame split 80197
    (Carrier.stop 221 schedule gridRef15x474) = true := by decide +kernel

theorem entered : Lift.Entry rule 80197 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,44,46⟩ 220 17 80197
    (Carrier.stop 221 schedule gridRef15x474) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80197 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80197 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 136, 139, 140, 141, 142, 144, 145, 147, 148, 149, 151, 155, 156, 157, 160, 161, 165, 173, 175, 179, 180, 181, 182, 183, 185, 186, 188, 192, 194, 195, 197, 199, 200, 201, 202, 203, 204, 208, 209, 210, 213, 214, 215, 216, 218, 219]

theorem transferred : RawEntry witness split 80197 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80197 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80197 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80197) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80197+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80197) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80197 frame ∧
      Highway (fun i => orbit v (80197+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x474
