import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x443 229 0x1000000100200300000000000100000000000100200000100000100200000000100200300000000100200300000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 3734
#last_grid gridRef17x443 runRef17x443

namespace Ref17x443
def rule := Lift.literal 228 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 203, 204, 208, 209, 212, 214, 217, 218, 219, 221, 222, 223, 227]
def split : Second.Split 15 := ⟨1,13,11,11,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000100200300000000000100000000000100200000100000100200000000100200300000000100200300000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 203, 204, 208, 209, 212, 214, 217, 218, 219, 221, 222, 223, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=228) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 203, 204, 208, 209, 212, 214, 217, 218, 219, 221, 222, 223, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 3734 (start 21) gridRef17x443 := runRef17x443

theorem grid : Lift.gate 229 15 21 frame split 49550
    (Carrier.stop 229 schedule gridRef17x443) = true := by decide +kernel

theorem entered : Lift.Entry rule 49550 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,34,40⟩ 228 21 49550
    (Carrier.stop 229 schedule gridRef17x443) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49550 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49550 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 203, 204, 208, 209, 212, 214, 217, 218, 219, 221, 222, 223, 227]

theorem transferred : RawEntry witness split 49550 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49550 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49550 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=49550) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49550+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=49550) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49550 frame ∧
      Highway (fun i => orbit v (49550+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x443
