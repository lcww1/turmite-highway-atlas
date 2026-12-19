import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x336 185 0xe00f01001101201301401500000100000100200000100000100000100200300400000000100000100000000100200300000000100200000000000000000000000100000100000100000100000000100000000000100000100200000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 4145
#last_grid gridRef15x336 runRef15x336

namespace Ref15x336
def rule := Lift.literal 184 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 152, 156, 157, 159, 161, 162, 167, 169, 171, 174, 176]
def split : Second.Split 13 := ⟨8,11,13,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01001101201301401500000100000100200000100000100000100200300400000000100000100000000100200300000000100200000000000000000000000100000100000100000100000000100000000000100000100200000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 152, 156, 157, 159, 161, 162, 167, 169, 171, 174, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=184) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 152, 156, 157, 159, 161, 162, 167, 169, 171, 174, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 4145 (start 19) gridRef15x336 := runRef15x336

theorem grid : Lift.gate 185 13 19 frame split 48031
    (Carrier.stop 185 schedule gridRef15x336) = true := by decide +kernel

theorem entered : Lift.Entry rule 48031 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,40,36⟩ 184 19 48031
    (Carrier.stop 185 schedule gridRef15x336) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48031 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48031 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 142, 143, 144, 145, 146, 147, 148, 151, 152, 156, 157, 159, 161, 162, 167, 169, 171, 174, 176]

theorem transferred : RawEntry witness split 48031 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48031 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48031 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48031) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48031+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48031) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48031 frame ∧
      Highway (fun i => orbit v (48031+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x336
