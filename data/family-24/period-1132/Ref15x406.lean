import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x406 239 0xe00f00000000100000000100000000100200000100200000000000000000000100200300400000100200300000000000000000100000000000100200300000000000100200300000000100200000000000100000000100000100200300400500600700000000100000100200300400500000100000000100200300000100200300000000000000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 7063
#last_grid gridRef15x406 runRef15x406

namespace Ref15x406
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 205, 206, 207, 208, 209, 213, 218, 219, 220, 221, 222, 223, 226, 229, 230, 232, 233, 235, 236]
def split : Second.Split 13 := ⟨8,6,13,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000100000000100000000100200000100200000000000000000000100200300400000100200300000000000000000100000000000100200300000000000100200300000000100200000000000100000000100000100200300400500600700000000100000100200300400500000100000000100200300000100200300000000000000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 205, 206, 207, 208, 209, 213, 218, 219, 220, 221, 222, 223, 226, 229, 230, 232, 233, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 205, 206, 207, 208, 209, 213, 218, 219, 220, 221, 222, 223, 226, 229, 230, 232, 233, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 7063 (start 14) gridRef15x406 := runRef15x406

theorem grid : Lift.gate 239 13 14 frame split 61459
    (Carrier.stop 239 schedule gridRef15x406) = true := by decide +kernel

theorem entered : Lift.Entry rule 61459 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,42,33⟩ 238 14 61459
    (Carrier.stop 239 schedule gridRef15x406) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61459 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61459 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 150, 151, 152, 156, 160, 161, 163, 169, 171, 172, 180, 182, 183, 185, 186, 187, 190, 191, 195, 196, 197, 201, 202, 203, 205, 206, 207, 208, 209, 213, 218, 219, 220, 221, 222, 223, 226, 229, 230, 232, 233, 235, 236]

theorem transferred : RawEntry witness split 61459 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61459 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61459 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61459) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61459+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61459) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61459 frame ∧
      Highway (fun i => orbit v (61459+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x406
