import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x669 222 0x1001101200000100200000000100200000100000100000000100200300400500000000000100000100000100200000100200000000100000000000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 10567
#last_grid gridRef17x669 runRef17x669

namespace Ref17x669
def rule := Lift.literal 221 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 194, 196, 198, 199, 200, 206, 207, 209, 211, 214, 215, 218]
def split : Second.Split 15 := ⟨10,0,2,2,13,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x1001101200000100200000000100200000100000100000000100200300400500000000000100000100000100200000100200000000100000000000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 194, 196, 198, 199, 200, 206, 207, 209, 211, 214, 215, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 194, 196, 198, 199, 200, 206, 207, 209, 211, 214, 215, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 10567 (start 17) gridRef17x669 := runRef17x669

theorem grid : Lift.gate 222 22 17 frame split 100891
    (Carrier.stop 222 schedule gridRef17x669) = true := by decide +kernel

theorem entered : Lift.Entry rule 100891 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,47,44⟩ 221 17 100891
    (Carrier.stop 222 schedule gridRef17x669) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100891 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100891 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 194, 196, 198, 199, 200, 206, 207, 209, 211, 214, 215, 218]

theorem transferred : RawEntry witness split 100891 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100891 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100891 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=100891) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100891+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=100891) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100891 frame ∧
      Highway (fun i => orbit v (100891+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x669
