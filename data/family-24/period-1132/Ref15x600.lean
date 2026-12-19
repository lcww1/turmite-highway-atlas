import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x600 201 0xe00f00000100200000100200300000000100000000000100200000100200000000000100200300400000000100000100200300400500600000100000100200000000100200300400000000100000000000000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 3428
#last_grid gridRef15x600 runRef15x600

namespace Ref15x600
def rule := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 157, 158, 161, 163, 170, 172, 173, 178, 179, 180, 183, 186, 187, 188, 190, 191, 195, 198]
def split : Second.Split 13 := ⟨7,5,1,3,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f00000100200000100200300000000100000000000100200000100200000000000100200300400000000100000100200300400500600000100000100200000000100200300400000000100000000000000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 157, 158, 161, 163, 170, 172, 173, 178, 179, 180, 183, 186, 187, 188, 190, 191, 195, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 157, 158, 161, 163, 170, 172, 173, 178, 179, 180, 183, 186, 187, 188, 190, 191, 195, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 3428 (start 11) gridRef15x600 := runRef15x600

theorem grid : Lift.gate 201 20 11 frame split 36334
    (Carrier.stop 201 schedule gridRef15x600) = true := by decide +kernel

theorem entered : Lift.Entry rule 36334 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,37,33⟩ 200 11 36334
    (Carrier.stop 201 schedule gridRef15x600) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36334 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36334 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 157, 158, 161, 163, 170, 172, 173, 178, 179, 180, 183, 186, 187, 188, 190, 191, 195, 198]

theorem transferred : RawEntry witness split 36334 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36334 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36334 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36334) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36334+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36334) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36334 frame ∧
      Highway (fun i => orbit v (36334+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x600
