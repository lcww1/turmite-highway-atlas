import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x222 238 0x1000000000100000100000000000000100000100000100000000000000000100200000000100200000100200300400500000100000000100000100200300400500000000000100000100000100200300000000000100200000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 4917
#last_grid gridRef17x222 runRef17x222

namespace Ref17x222
def rule := Lift.literal 237 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 183, 184, 188, 190, 192, 193, 194, 200, 202, 203, 205, 211, 214, 215, 218, 219, 220, 221, 222, 224, 226, 228, 229, 230, 231, 233, 235, 236]
def split : Second.Split 15 := ⟨12,0,1,0,13,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0x1000000000100000100000000000000100000100000100000000000000000100200000000100200000100200300400500000100000000100000100200300400500000000000100000100000100200300000000000100200000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 183, 184, 188, 190, 192, 193, 194, 200, 202, 203, 205, 211, 214, 215, 218, 219, 220, 221, 222, 224, 226, 228, 229, 230, 231, 233, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=237) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 183, 184, 188, 190, 192, 193, 194, 200, 202, 203, 205, 211, 214, 215, 218, 219, 220, 221, 222, 224, 226, 228, 229, 230, 231, 233, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 4917 (start 23) gridRef17x222 := runRef17x222

theorem grid : Lift.gate 238 13 23 frame split 55771
    (Carrier.stop 238 schedule gridRef17x222) = true := by decide +kernel

theorem entered : Lift.Entry rule 55771 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,32,37⟩ 237 23 55771
    (Carrier.stop 238 schedule gridRef17x222) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55771 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55771 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 183, 184, 188, 190, 192, 193, 194, 200, 202, 203, 205, 211, 214, 215, 218, 219, 220, 221, 222, 224, 226, 228, 229, 230, 231, 233, 235, 236]

theorem transferred : RawEntry witness split 55771 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55771 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55771 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55771) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55771+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55771) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55771 frame ∧
      Highway (fun i => orbit v (55771+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x222
