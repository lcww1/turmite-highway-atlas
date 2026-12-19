import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x384 213 0xe00f00000100200000100200300400000000000100200000000100000100200300400000100200000100000000100200000100000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 5976
#last_grid gridRef15x384 runRef15x384

namespace Ref15x384
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 180, 183, 184, 186, 189, 194, 196, 197, 200, 201, 202, 207, 210]
def split : Second.Split 13 := ⟨8,8,7,2,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f00000100200000100200300400000000000100200000000100000100200300400000100200000100000000100200000100000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 180, 183, 184, 186, 189, 194, 196, 197, 200, 201, 202, 207, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 180, 183, 184, 186, 189, 194, 196, 197, 200, 201, 202, 207, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 5976 (start 23) gridRef15x384 := runRef15x384

theorem grid : Lift.gate 213 13 23 frame split 48177
    (Carrier.stop 213 schedule gridRef15x384) = true := by decide +kernel

theorem entered : Lift.Entry rule 48177 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,36,35⟩ 212 23 48177
    (Carrier.stop 213 schedule gridRef15x384) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48177 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48177 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 180, 183, 184, 186, 189, 194, 196, 197, 200, 201, 202, 207, 210]

theorem transferred : RawEntry witness split 48177 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48177 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48177 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48177) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48177+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48177) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48177 frame ∧
      Highway (fun i => orbit v (48177+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x384
