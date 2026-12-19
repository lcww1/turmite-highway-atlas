import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x989 164 0xf01001101200000000100000100000000000100200000000100200000000100200000100000000100000000100200300000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 3981
#last_grid gridRef16x989 runRef16x989

namespace Ref16x989
def rule := Lift.literal 163 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 158, 159]
def split : Second.Split 14 := ⟨6,12,0,5,0,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf01001101200000000100000100000000000100200000000100200000000100200000100000000100000000100200300000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=163) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 3981 (start 23) gridRef16x989 := runRef16x989

theorem grid : Lift.gate 164 20 23 frame split 34791
    (Carrier.stop 164 schedule gridRef16x989) = true := by decide +kernel

theorem entered : Lift.Entry rule 34791 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,31,28⟩ 163 23 34791
    (Carrier.stop 164 schedule gridRef16x989) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34791 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34791 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 158, 159]

theorem transferred : RawEntry witness split 34791 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34791 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34791 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34791) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34791+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34791) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34791 frame ∧
      Highway (fun i => orbit v (34791+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x989
