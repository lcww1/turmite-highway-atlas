import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x262 240 0xe00000100000000100000100200300000100200300400500600700800000100000100000000100200000100200300000000000000100000000000100000100200000000100000100000000000000100200000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 25 "" 16384 24734
#last_grid gridRef15x262 runRef15x262

namespace Ref15x262
def rule := Lift.literal 239 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 212, 215, 216, 218, 220, 229, 233, 235, 236, 238]
def split : Second.Split 13 := ⟨9,5,3,1,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00000100000000100000100200300000100200300400500600700800000100000100000000100200000100200300000000000000100000000000100000100200000000100000100000000000000100200000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 212, 215, 216, 218, 220, 229, 233, 235, 236, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 212, 215, 216, 218, 220, 229, 233, 235, 236, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 24734 (start 25) gridRef15x262 := runRef15x262

theorem grid : Lift.gate 240 16 25 frame split 144817
    (Carrier.stop 240 schedule gridRef15x262) = true := by decide +kernel

theorem entered : Lift.Entry rule 144817 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-18,54,49⟩ 239 25 144817
    (Carrier.stop 240 schedule gridRef15x262) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 144817 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 144817 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 212, 215, 216, 218, 220, 229, 233, 235, 236, 238]

theorem transferred : RawEntry witness split 144817 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 144817 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 144817 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=144817) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (144817+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=144817) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 144817 frame ∧
      Highway (fun i => orbit v (144817+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x262
