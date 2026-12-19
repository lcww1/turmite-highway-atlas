import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x070 213 0xe00f00000000100000100200000100000100000100000000000100000100200300000100000000000000000100200000100200000000100000100200300400000100000100000000100200000000100000100200300400000000000100200300000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 5589
#last_grid gridRef15x070 runRef15x070

namespace Ref15x070
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 186, 187, 188, 190, 194, 196, 197, 198, 200, 202, 204, 207, 209, 210]
def split : Second.Split 13 := ⟨10,6,13,0,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000100000100200000100000100000100000000000100000100200300000100000000000000000100200000100200000000100000100200300400000100000100000000100200000000100000100200300400000000000100200300000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 186, 187, 188, 190, 194, 196, 197, 198, 200, 202, 204, 207, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 186, 187, 188, 190, 194, 196, 197, 198, 200, 202, 204, 207, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 5589 (start 12) gridRef15x070 := runRef15x070

theorem grid : Lift.gate 213 21 12 frame split 51631
    (Carrier.stop 213 schedule gridRef15x070) = true := by decide +kernel

theorem entered : Lift.Entry rule 51631 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-26,33,44⟩ 212 12 51631
    (Carrier.stop 213 schedule gridRef15x070) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51631 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51631 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 152, 153, 154, 159, 161, 162, 165, 166, 168, 170, 175, 177, 178, 181, 184, 185, 186, 187, 188, 190, 194, 196, 197, 198, 200, 202, 204, 207, 209, 210]

theorem transferred : RawEntry witness split 51631 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51631 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51631 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51631) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51631+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51631) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51631 frame ∧
      Highway (fun i => orbit v (51631+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x070
