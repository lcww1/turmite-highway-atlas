import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x210 246 0x1000000100000100000100200000000000100200300400500600700800900a00b00000100200300400000000000100000000000000000000100200300400500000000000100200300000000100200300400500600000000100200000000000100000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 10915
#last_grid gridRef17x210 runRef17x210

namespace Ref17x210
def rule := Lift.literal 245 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 235, 236, 237, 240, 242, 244]
def split : Second.Split 15 := ⟨0,13,2,12,0,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0x1000000100000100000100200000000000100200300400500600700800900a00b00000100200300400000000000100000000000000000000100200300400500000000000100200300000000100200300400500600000000100200000000000100000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 235, 236, 237, 240, 242, 244]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=245) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 235, 236, 237, 240, 242, 244]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 10915 (start 23) gridRef17x210 := runRef17x210

theorem grid : Lift.gate 246 24 23 frame split 106411
    (Carrier.stop 246 schedule gridRef17x210) = true := by decide +kernel

theorem entered : Lift.Entry rule 106411 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-25,46,52⟩ 245 23 106411
    (Carrier.stop 246 schedule gridRef17x210) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 106411 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 106411 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 244 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 235, 236, 237, 240, 242, 244]

theorem transferred : RawEntry witness split 106411 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 106411 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 106411 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=106411) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (106411+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=106411) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 106411 frame ∧
      Highway (fun i => orbit v (106411+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x210
