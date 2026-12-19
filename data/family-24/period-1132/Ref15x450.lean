import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x450 228 0xe00000100200000100000000100000000100000000000100200300400500000100000000000100000100200000100200300400000100200000100000100200300000000000000100200300000000100200300000100000000000000100200000100000000000100000100000100200300400500600000100200300000100200300000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 11766
#last_grid gridRef15x450 runRef15x450

namespace Ref15x450
def rule := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161, 162, 164, 167, 168, 169, 170, 172, 176, 177, 181, 182, 183, 184, 188, 190, 193, 198, 201, 203, 204, 205, 207, 213, 214, 215, 217, 218, 220, 221, 223, 226]
def split : Second.Split 13 := ⟨8,3,11,2,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,18),.west⟩
def schedule := 0xe00000100200000100000000100000000100000000000100200300400500000100000000000100000100200000100200300400000100200000100000100200300000000000000100200300000000100200300000100000000000000100200000100000000000100000100000100200300400500600000100200300000100200300000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161, 162, 164, 167, 168, 169, 170, 172, 176, 177, 181, 182, 183, 184, 188, 190, 193, 198, 201, 203, 204, 205, 207, 213, 214, 215, 217, 218, 220, 221, 223, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161, 162, 164, 167, 168, 169, 170, 172, 176, 177, 181, 182, 183, 184, 188, 190, 193, 198, 201, 203, 204, 205, 207, 213, 214, 215, 217, 218, 220, 221, 223, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 11766 (start 17) gridRef15x450 := runRef15x450

theorem grid : Lift.gate 228 19 17 frame split 102312
    (Carrier.stop 228 schedule gridRef15x450) = true := by decide +kernel

theorem entered : Lift.Entry rule 102312 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-28,40,54⟩ 227 17 102312
    (Carrier.stop 228 schedule gridRef15x450) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102312 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102312 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161, 162, 164, 167, 168, 169, 170, 172, 176, 177, 181, 182, 183, 184, 188, 190, 193, 198, 201, 203, 204, 205, 207, 213, 214, 215, 217, 218, 220, 221, 223, 226]

theorem transferred : RawEntry witness split 102312 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102312 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102312 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=102312) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102312+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=102312) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102312 frame ∧
      Highway (fun i => orbit v (102312+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x450
