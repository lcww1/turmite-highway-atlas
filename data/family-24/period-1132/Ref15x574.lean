import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x574 191 0xe00f01001100000100000000000100000100200300000000000000000100000100200000000100000000000000100000100200000100000000000100200000000000100000100000000100000100000000100000000000100000000100000000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 3987
#last_grid gridRef15x574 runRef15x574

namespace Ref15x574
def rule := Lift.literal 190 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 130, 131, 133, 134, 135, 137, 138, 140, 142, 143, 145, 147, 148, 149, 152, 153, 154, 156, 159, 161, 162, 163, 164, 166, 167, 170, 172, 173, 174, 175, 176, 180, 182, 183, 184, 186]
def split : Second.Split 13 := ⟨7,6,13,3,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01001100000100000000000100000100200300000000000000000100000100200000000100000000000000100000100200000100000000000100200000000000100000100000000100000100000000100000000000100000000100000000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 130, 131, 133, 134, 135, 137, 138, 140, 142, 143, 145, 147, 148, 149, 152, 153, 154, 156, 159, 161, 162, 163, 164, 166, 167, 170, 172, 173, 174, 175, 176, 180, 182, 183, 184, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 130, 131, 133, 134, 135, 137, 138, 140, 142, 143, 145, 147, 148, 149, 152, 153, 154, 156, 159, 161, 162, 163, 164, 166, 167, 170, 172, 173, 174, 175, 176, 180, 182, 183, 184, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 3987 (start 12) gridRef15x574 := runRef15x574

theorem grid : Lift.gate 191 13 12 frame split 39011
    (Carrier.stop 191 schedule gridRef15x574) = true := by decide +kernel

theorem entered : Lift.Entry rule 39011 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,28,34⟩ 190 12 39011
    (Carrier.stop 191 schedule gridRef15x574) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39011 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39011 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 130, 131, 133, 134, 135, 137, 138, 140, 142, 143, 145, 147, 148, 149, 152, 153, 154, 156, 159, 161, 162, 163, 164, 166, 167, 170, 172, 173, 174, 175, 176, 180, 182, 183, 184, 186]

theorem transferred : RawEntry witness split 39011 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39011 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39011 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39011) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39011+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39011) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39011 frame ∧
      Highway (fun i => orbit v (39011+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x574
