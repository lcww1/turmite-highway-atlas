import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x446 239 0x1001100000000100200000000100000100000100000100200300000100000000000100200000100000000100000100200300400000000000100200000100200000100200300000100000100200000000000000100200300400000100200000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 13562
#last_grid gridRef17x446 runRef17x446

namespace Ref17x446
def rule := Lift.literal 238 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 184, 185, 186, 187, 190, 192, 196, 199, 202, 203, 204, 209, 211, 212, 214, 217, 218, 219, 221, 225, 227, 229, 231, 232, 235, 236]
def split : Second.Split 15 := ⟨1,13,14,11,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1001100000000100200000000100000100000100000100200300000100000000000100200000100000000100000100200300400000000000100200000100200000100200300000100000100200000000000000100200300400000100200000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 184, 185, 186, 187, 190, 192, 196, 199, 202, 203, 204, 209, 211, 212, 214, 217, 218, 219, 221, 225, 227, 229, 231, 232, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=238) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 184, 185, 186, 187, 190, 192, 196, 199, 202, 203, 204, 209, 211, 212, 214, 217, 218, 219, 221, 225, 227, 229, 231, 232, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 13562 (start 23) gridRef17x446 := runRef17x446

theorem grid : Lift.gate 239 20 23 frame split 84858
    (Carrier.stop 239 schedule gridRef17x446) = true := by decide +kernel

theorem entered : Lift.Entry rule 84858 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,41,40⟩ 238 23 84858
    (Carrier.stop 239 schedule gridRef17x446) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84858 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84858 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 184, 185, 186, 187, 190, 192, 196, 199, 202, 203, 204, 209, 211, 212, 214, 217, 218, 219, 221, 225, 227, 229, 231, 232, 235, 236]

theorem transferred : RawEntry witness split 84858 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84858 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84858 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84858) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84858+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84858) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84858 frame ∧
      Highway (fun i => orbit v (84858+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x446
