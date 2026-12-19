import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x137 234 0xe00f00000100000100200300000100200000000000000000100200300000000000100000100200300400000000100200000000000100200300400500600000000000000000100000000100000100000000100000100200000100000100200000100000100200300000000100000000100200300400500600000100000100200000100200300000100200300400500000100000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10628
#last_grid gridRef15x137 runRef15x137

namespace Ref15x137
def rule := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 136, 138, 144, 148, 151, 153, 160, 161, 163, 164, 168, 170, 173, 175, 178, 180, 181, 183, 185, 186, 188, 189, 190, 191, 192, 199, 200, 201, 204, 205, 210, 212, 213, 214, 218, 219, 220, 221, 222, 225, 229, 231]
def split : Second.Split 13 := ⟨0,9,11,10,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,12),.west⟩
def schedule := 0xe00f00000100000100200300000100200000000000000000100200300000000000100000100200300400000000100200000000000100200300400500600000000000000000100000000100000100000000100000100200000100000100200000100000100200300000000100000000100200300400500600000100000100200000100200300000100200300400500000100000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 136, 138, 144, 148, 151, 153, 160, 161, 163, 164, 168, 170, 173, 175, 178, 180, 181, 183, 185, 186, 188, 189, 190, 191, 192, 199, 200, 201, 204, 205, 210, 212, 213, 214, 218, 219, 220, 221, 222, 225, 229, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 136, 138, 144, 148, 151, 153, 160, 161, 163, 164, 168, 170, 173, 175, 178, 180, 181, 183, 185, 186, 188, 189, 190, 191, 192, 199, 200, 201, 204, 205, 210, 212, 213, 214, 218, 219, 220, 221, 222, 225, 229, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 10628 (start 17) gridRef15x137 := runRef15x137

theorem grid : Lift.gate 234 18 17 frame split 99424
    (Carrier.stop 234 schedule gridRef15x137) = true := by decide +kernel

theorem entered : Lift.Entry rule 99424 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-31,55,50⟩ 233 17 99424
    (Carrier.stop 234 schedule gridRef15x137) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99424 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99424 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 117, 120, 121, 122, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 136, 138, 144, 148, 151, 153, 160, 161, 163, 164, 168, 170, 173, 175, 178, 180, 181, 183, 185, 186, 188, 189, 190, 191, 192, 199, 200, 201, 204, 205, 210, 212, 213, 214, 218, 219, 220, 221, 222, 225, 229, 231]

theorem transferred : RawEntry witness split 99424 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99424 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99424 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=99424) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99424+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=99424) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99424 frame ∧
      Highway (fun i => orbit v (99424+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x137
