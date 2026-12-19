import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x532 224 0xe00f00000100000100000000100000100200000000100000000100000000000100200300400500000000000000100000000100200000000100000100000000100000000100000100000000100200000100000000100000000100200300000000100000000000100200300400000100000100000000000000000000100200000100200300000000100200300000000100000100000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 5009
#last_grid gridRef15x532 runRef15x532

namespace Ref15x532
def rule := Lift.literal 223 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 127, 129, 130, 134, 135, 139, 142, 143, 144, 145, 146, 147, 149, 151, 156, 157, 158, 160, 161, 165, 166, 168, 169, 171, 174, 175, 177, 179, 180, 182, 183, 185, 187, 188, 191, 192, 194, 195, 196, 197, 203, 204, 205, 207, 208, 210, 211, 214, 216, 217, 219, 221]
def split : Second.Split 13 := ⟨7,9,13,3,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000100000100000000100000100200000000100000000100000000000100200300400500000000000000100000000100200000000100000100000000100000000100000100000000100200000100000000100000000100200300000000100000000000100200300400000100000100000000000000000000100200000100200300000000100200300000000100000100000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 127, 129, 130, 134, 135, 139, 142, 143, 144, 145, 146, 147, 149, 151, 156, 157, 158, 160, 161, 165, 166, 168, 169, 171, 174, 175, 177, 179, 180, 182, 183, 185, 187, 188, 191, 192, 194, 195, 196, 197, 203, 204, 205, 207, 208, 210, 211, 214, 216, 217, 219, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=223) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 127, 129, 130, 134, 135, 139, 142, 143, 144, 145, 146, 147, 149, 151, 156, 157, 158, 160, 161, 165, 166, 168, 169, 171, 174, 175, 177, 179, 180, 182, 183, 185, 187, 188, 191, 192, 194, 195, 196, 197, 203, 204, 205, 207, 208, 210, 211, 214, 216, 217, 219, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 5009 (start 17) gridRef15x532 := runRef15x532

theorem grid : Lift.gate 224 13 17 frame split 47199
    (Carrier.stop 224 schedule gridRef15x532) = true := by decide +kernel

theorem entered : Lift.Entry rule 47199 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,35,36⟩ 223 17 47199
    (Carrier.stop 224 schedule gridRef15x532) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47199 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47199 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 127, 129, 130, 134, 135, 139, 142, 143, 144, 145, 146, 147, 149, 151, 156, 157, 158, 160, 161, 165, 166, 168, 169, 171, 174, 175, 177, 179, 180, 182, 183, 185, 187, 188, 191, 192, 194, 195, 196, 197, 203, 204, 205, 207, 208, 210, 211, 214, 216, 217, 219, 221]

theorem transferred : RawEntry witness split 47199 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47199 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47199 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47199) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47199+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47199) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47199 frame ∧
      Highway (fun i => orbit v (47199+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x532
