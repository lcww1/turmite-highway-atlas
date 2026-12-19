import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x768 205 0xe00000000100000100000100000000100200300400000000000000100200000000100200000100000000100200000100000100200300400500000000100000100200000100200300400000100200000000100000100000100000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 3588
#last_grid gridRef15x768 runRef15x768

namespace Ref15x768
def rule := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 147, 149, 151, 152, 155, 160, 163, 165, 166, 172, 174, 177, 178, 180, 183, 184, 187, 188, 189, 190, 195, 196, 198, 200, 202, 203]
def split : Second.Split 13 := ⟨6,5,1,4,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00000000100000100000100000000100200300400000000000000100200000000100200000100000000100200000100000100200300400500000000100000100200000100200300400000100200000000100000100000100000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 147, 149, 151, 152, 155, 160, 163, 165, 166, 172, 174, 177, 178, 180, 183, 184, 187, 188, 189, 190, 195, 196, 198, 200, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 147, 149, 151, 152, 155, 160, 163, 165, 166, 172, 174, 177, 178, 180, 183, 184, 187, 188, 189, 190, 195, 196, 198, 200, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 3588 (start 11) gridRef15x768 := runRef15x768

theorem grid : Lift.gate 205 20 11 frame split 37642
    (Carrier.stop 205 schedule gridRef15x768) = true := by decide +kernel

theorem entered : Lift.Entry rule 37642 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,35,36⟩ 204 11 37642
    (Carrier.stop 205 schedule gridRef15x768) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37642 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37642 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 147, 149, 151, 152, 155, 160, 163, 165, 166, 172, 174, 177, 178, 180, 183, 184, 187, 188, 189, 190, 195, 196, 198, 200, 202, 203]

theorem transferred : RawEntry witness split 37642 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37642 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37642 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37642) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37642+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37642) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37642 frame ∧
      Highway (fun i => orbit v (37642+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x768
