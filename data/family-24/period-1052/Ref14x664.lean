import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x664 196 0xd00e00f01001101200000000100200000000100200300400000100000000100200300000100000000100000100200000000100200000000100000000000100200300000100200000000000000100000100000000100200300400500600700800900000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 10543
#last_grid gridRef14x664 runRef14x664

namespace Ref14x664
def rule := Lift.literal 195 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 160, 163, 164, 167, 169, 170, 172, 176, 177, 179, 184, 185, 188, 189]
def split : Second.Split 12 := ⟨5,3,11,4,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-22),.east⟩
def schedule := 0xd00e00f01001101200000000100200000000100200300400000100000000100200300000100000000100000100200000000100200000000100000000000100200300000100200000000000000100000100000000100200300400500600700800900000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 160, 163, 164, 167, 169, 170, 172, 176, 177, 179, 184, 185, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 160, 163, 164, 167, 169, 170, 172, 176, 177, 179, 184, 185, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 10543 (start 23) gridRef14x664 := runRef14x664

theorem grid : Lift.gate 196 15 23 frame split 77704
    (Carrier.stop 196 schedule gridRef14x664) = true := by decide +kernel

theorem entered : Lift.Entry rule 77704 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-25,46,45⟩ 195 23 77704
    (Carrier.stop 196 schedule gridRef14x664) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77704 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77704 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 151, 155, 156, 157, 159, 160, 163, 164, 167, 169, 170, 172, 176, 177, 179, 184, 185, 188, 189]

theorem transferred : RawEntry witness split 77704 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77704 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77704 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=77704) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77704+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=77704) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77704 frame ∧
      Highway (fun i => orbit v (77704+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x664
