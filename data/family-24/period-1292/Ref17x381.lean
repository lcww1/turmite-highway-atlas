import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x381 231 0x1000000100200300400000000100000000000100200300000000000100200300000100200300400500600000000000100200300000100200000000100000100200300400500000000000000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 31 "" 16384 22137
#last_grid gridRef17x381 runRef17x381

namespace Ref17x381
def rule := Lift.literal 230 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 182, 183, 184, 190, 192, 193, 196, 200, 201, 202, 209, 213, 214, 215, 219, 220, 221, 223, 224, 229]
def split : Second.Split 15 := ⟨1,9,13,11,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,-23),.south⟩
def schedule := 0x1000000100200300400000000100000000000100200300000000000100200300000100200300400500600000000000100200300000100200000000100000100200300400500000000000000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 182, 183, 184, 190, 192, 193, 196, 200, 201, 202, 209, 213, 214, 215, 219, 220, 221, 223, 224, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=230) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 182, 183, 184, 190, 192, 193, 196, 200, 201, 202, 209, 213, 214, 215, 219, 220, 221, 223, 224, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 22137 (start 31) gridRef17x381 := runRef17x381

theorem grid : Lift.gate 231 16 31 frame split 161551
    (Carrier.stop 231 schedule gridRef17x381) = true := by decide +kernel

theorem entered : Lift.Entry rule 161551 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-27,56,56⟩ 230 31 161551
    (Carrier.stop 231 schedule gridRef17x381) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 161551 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 161551 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 182, 183, 184, 190, 192, 193, 196, 200, 201, 202, 209, 213, 214, 215, 219, 220, 221, 223, 224, 229]

theorem transferred : RawEntry witness split 161551 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 161551 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 161551 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=161551) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (161551+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=161551) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 161551 frame ∧
      Highway (fun i => orbit v (161551+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x381
