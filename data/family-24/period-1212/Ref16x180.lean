import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x180 232 0xf01001101200000000000000100200300400000000000000100200300400000100200300000000100000000100200000100000100000100000000000100000100200000100200300400500000100000100200300400500000000000000000000000100000000100200000100000000000000100200300400000100200000100000000000000100200300000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 5513
#last_grid gridRef16x180 runRef16x180

namespace Ref16x180
def rule := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 164, 165, 167, 168, 169, 170, 171, 172, 173, 179, 181, 187, 190, 192, 193, 194, 196, 198, 200, 203, 204, 206, 207, 211, 216, 217, 218, 219, 224, 225, 226, 227]
def split : Second.Split 14 := ⟨11,0,14,0,12,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xf01001101200000000000000100200300400000000000000100200300400000100200300000000100000000100200000100000100000100000000000100000100200000100200300400500000100000100200300400500000000000000000000000100000000100200000100000000000000100200300400000100200000100000000000000100200300000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 164, 165, 167, 168, 169, 170, 171, 172, 173, 179, 181, 187, 190, 192, 193, 194, 196, 198, 200, 203, 204, 206, 207, 211, 216, 217, 218, 219, 224, 225, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 164, 165, 167, 168, 169, 170, 171, 172, 173, 179, 181, 187, 190, 192, 193, 194, 196, 198, 200, 203, 204, 206, 207, 211, 216, 217, 218, 219, 224, 225, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 5513 (start 12) gridRef16x180 := runRef16x180

theorem grid : Lift.gate 232 14 12 frame split 46475
    (Carrier.stop 232 schedule gridRef16x180) = true := by decide +kernel

theorem entered : Lift.Entry rule 46475 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,34,35⟩ 231 12 46475
    (Carrier.stop 232 schedule gridRef16x180) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46475 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46475 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 164, 165, 167, 168, 169, 170, 171, 172, 173, 179, 181, 187, 190, 192, 193, 194, 196, 198, 200, 203, 204, 206, 207, 211, 216, 217, 218, 219, 224, 225, 226, 227]

theorem transferred : RawEntry witness split 46475 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46475 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46475 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46475) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46475+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46475) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46475 frame ∧
      Highway (fun i => orbit v (46475+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x180
