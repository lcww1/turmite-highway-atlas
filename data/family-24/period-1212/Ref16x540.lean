import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x540 215 0xf01001101201301400000000000000100000000100200300400000000000100200000100200000100000000100000100000100000000000100200300000000000100200000100200300400500000000100000100200300000100200000000100000100200000100000100000100200000100000000100200300000100000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 8109
#last_grid gridRef16x540 runRef16x540

namespace Ref16x540
def rule := Lift.literal 214 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 156, 160, 162, 163, 169, 172, 173, 174, 178, 179, 180, 182, 184, 186, 187, 189, 192, 195, 196, 197, 202, 203, 205, 206, 207, 208]
def split : Second.Split 14 := ⟨2,10,0,9,2,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0xf01001101201301400000000000000100000000100200300400000000000100200000100200000100000000100000100000100000000000100200300000000000100200000100200300400500000000100000100200300000100200000000100000100200000100000100000100200000100000000100200300000100000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 156, 160, 162, 163, 169, 172, 173, 174, 178, 179, 180, 182, 184, 186, 187, 189, 192, 195, 196, 197, 202, 203, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 156, 160, 162, 163, 169, 172, 173, 174, 178, 179, 180, 182, 184, 186, 187, 189, 192, 195, 196, 197, 202, 203, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 8109 (start 23) gridRef16x540 := runRef16x540

theorem grid : Lift.gate 215 19 23 frame split 54563
    (Carrier.stop 215 schedule gridRef16x540) = true := by decide +kernel

theorem entered : Lift.Entry rule 54563 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-14,33,34⟩ 214 23 54563
    (Carrier.stop 215 schedule gridRef16x540) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54563 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54563 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 156, 160, 162, 163, 169, 172, 173, 174, 178, 179, 180, 182, 184, 186, 187, 189, 192, 195, 196, 197, 202, 203, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 54563 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54563 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54563 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=54563) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54563+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=54563) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54563 frame ∧
      Highway (fun i => orbit v (54563+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x540
