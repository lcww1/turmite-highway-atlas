import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x850 216 0x1000000100000100000000000000100200300000000100200000100000100200300400000000100200000100000000100000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 6101
#last_grid gridRef17x850 runRef17x850

namespace Ref17x850
def rule := Lift.literal 215 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 185, 186, 188, 191, 192, 197, 199, 202, 203, 207, 208, 209, 210, 212, 214]
def split : Second.Split 15 := ⟨3,11,2,9,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x1000000100000100000000000000100200300000000100200000100000100200300400000000100200000100000000100000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 185, 186, 188, 191, 192, 197, 199, 202, 203, 207, 208, 209, 210, 212, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 185, 186, 188, 191, 192, 197, 199, 202, 203, 207, 208, 209, 210, 212, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 6101 (start 17) gridRef17x850 := runRef17x850

theorem grid : Lift.gate 216 19 17 frame split 61067
    (Carrier.stop 216 schedule gridRef17x850) = true := by decide +kernel

theorem entered : Lift.Entry rule 61067 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,39,35⟩ 215 17 61067
    (Carrier.stop 216 schedule gridRef17x850) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61067 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61067 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 185, 186, 188, 191, 192, 197, 199, 202, 203, 207, 208, 209, 210, 212, 214]

theorem transferred : RawEntry witness split 61067 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61067 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61067 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61067) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61067+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61067) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61067 frame ∧
      Highway (fun i => orbit v (61067+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x850
