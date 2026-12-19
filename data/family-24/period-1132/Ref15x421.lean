import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x421 218 0xe00f00000000000100000100200300400000100000000000100000100200000100200300000000000000000100200000100200000100000100000000000000100200300000100200000000000000100200000000100000100200300000100000000000100000000000000000000000000100000000100000100000100000100200000100200000000000000000000000100200300400000100200000100200000000000000000100000100000000000000000100200000000100000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 8245
#last_grid gridRef15x421 runRef15x421

namespace Ref15x421
def rule := Lift.literal 217 [13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 206, 211, 213, 214, 215]
def split : Second.Split 13 := ⟨2,6,1,8,5,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,1),.west⟩
def schedule := 0xe00f00000000000100000100200300400000100000000000100000100200000100200300000000000000000100200000100200000100000100000000000000100200300000100200000000000000100200000000100000100200300000100000000000100000000000000000000000000100000000100000100000100000100200000100200000000000000000000000100200300400000100200000100200000000000000000100000100000000000000000100200000000100000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 206, 211, 213, 214, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=217) (rs:=[13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 206, 211, 213, 214, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 8245 (start 20) gridRef15x421 := runRef15x421

theorem grid : Lift.gate 218 32 20 frame split 65238
    (Carrier.stop 218 schedule gridRef15x421) = true := by decide +kernel

theorem entered : Lift.Entry rule 65238 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,40,40⟩ 217 20 65238
    (Carrier.stop 218 schedule gridRef15x421) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65238 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65238 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 206, 211, 213, 214, 215]

theorem transferred : RawEntry witness split 65238 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65238 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65238 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65238) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65238+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=65238) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65238 frame ∧
      Highway (fun i => orbit v (65238+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x421
