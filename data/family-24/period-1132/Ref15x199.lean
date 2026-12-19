import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x199 208 0xe00000000100200000100200300400500000100000100200300000000100200300000000000100000000100000000100000000000000100200000100200000000100000100200300400500000100200000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 9599
#last_grid gridRef15x199 runRef15x199

namespace Ref15x199
def rule := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 157, 163, 165, 166, 169, 172, 173, 174, 175, 177, 178, 180, 181, 183, 184, 185, 189, 190, 194, 196, 202, 205, 206]
def split : Second.Split 13 := ⟨9,9,10,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000100200000100200300400500000100000100200300000000100200300000000000100000000100000000100000000000000100200000100200000000100000100200300400500000100200000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 157, 163, 165, 166, 169, 172, 173, 174, 175, 177, 178, 180, 181, 183, 184, 185, 189, 190, 194, 196, 202, 205, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 157, 163, 165, 166, 169, 172, 173, 174, 175, 177, 178, 180, 181, 183, 184, 185, 189, 190, 194, 196, 202, 205, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 9599 (start 20) gridRef15x199 := runRef15x199

theorem grid : Lift.gate 208 13 20 frame split 66255
    (Carrier.stop 208 schedule gridRef15x199) = true := by decide +kernel

theorem entered : Lift.Entry rule 66255 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,35,37⟩ 207 20 66255
    (Carrier.stop 208 schedule gridRef15x199) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66255 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66255 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 157, 163, 165, 166, 169, 172, 173, 174, 175, 177, 178, 180, 181, 183, 184, 185, 189, 190, 194, 196, 202, 205, 206]

theorem transferred : RawEntry witness split 66255 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66255 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66255 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66255) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66255+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66255) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66255 frame ∧
      Highway (fun i => orbit v (66255+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x199
