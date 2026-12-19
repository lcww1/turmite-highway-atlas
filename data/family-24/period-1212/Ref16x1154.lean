import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1154 240 0xf01001100000100000100200300000100200300000000100200300400500600700800000000000100000100000000000100000100200000000100000100000000000100000000000100200300000100000000000000100200300000000000000000000000100000000000000000000000000100200300000000100200000000100200300000100000100000000000100200000100200300400500000100200000100200000000100200300400000000100000100200000000100200300000100200000000100000000100000100200000000000000000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 7788
#last_grid gridRef16x1154 runRef16x1154

namespace Ref16x1154
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 206, 208, 209, 210, 212, 214, 215, 216, 225, 226, 230, 234, 236]
def split : Second.Split 14 := ⟨6,1,0,5,11,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf01001100000100000100200300000100200300000000100200300400500600700800000000000100000100000000000100000100200000000100000100000000000100000000000100200300000100000000000000100200300000000000000000000000100000000000000000000000000100200300000000100200000000100200300000100000100000000000100200000100200300400500000100200000100200000000100200300400000000100000100200000000100200300000100200000000100000000100000100200000000000000000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 206, 208, 209, 210, 212, 214, 215, 216, 225, 226, 230, 234, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 206, 208, 209, 210, 212, 214, 215, 216, 225, 226, 230, 234, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 7788 (start 20) gridRef16x1154 := runRef16x1154

theorem grid : Lift.gate 240 13 20 frame split 61929
    (Carrier.stop 240 schedule gridRef16x1154) = true := by decide +kernel

theorem entered : Lift.Entry rule 61929 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,48,33⟩ 239 20 61929
    (Carrier.stop 240 schedule gridRef16x1154) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61929 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61929 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [14, 30, 46, 62, 78, 93, 94, 96, 97, 98, 99, 100, 101, 104, 106, 107, 109, 110, 113, 117, 118, 121, 123, 124, 129, 130, 133, 136, 142, 145, 146, 147, 149, 151, 155, 156, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 184, 185, 186, 188, 192, 193, 194, 196, 197, 198, 200, 202, 203, 206, 208, 209, 210, 212, 214, 215, 216, 225, 226, 230, 234, 236]

theorem transferred : RawEntry witness split 61929 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61929 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61929 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=61929) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61929+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=61929) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61929 frame ∧
      Highway (fun i => orbit v (61929+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1154
