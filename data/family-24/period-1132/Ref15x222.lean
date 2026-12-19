import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x222 227 0xe00000100200000000000100000000000100200300000000100200300000100000100200000100000100200000000100200300400000100200000000100000000000000000100000100000000100000000000000100200300400500000100200000100200300000000100000100000100000000000000100200000000100000100200300400000000100000100000100200000100000000100200000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7565
#last_grid gridRef15x222 runRef15x222

namespace Ref15x222
def rule := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 181, 182, 183, 184, 185, 187, 188, 191, 196, 197, 200, 202, 205, 207, 211, 212, 216, 217, 218, 220, 221, 222, 225]
def split : Second.Split 13 := ⟨9,8,1,1,3,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xe00000100200000000000100000000000100200300000000100200300000100000100200000100000100200000000100200300400000100200000000100000000000000000100000100000000100000000000000100200300400500000100200000100200300000000100000100000100000000000000100200000000100000100200300400000000100000100000100200000100000000100200000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 181, 182, 183, 184, 185, 187, 188, 191, 196, 197, 200, 202, 205, 207, 211, 212, 216, 217, 218, 220, 221, 222, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 181, 182, 183, 184, 185, 187, 188, 191, 196, 197, 200, 202, 205, 207, 211, 212, 216, 217, 218, 220, 221, 222, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 7565 (start 17) gridRef15x222 := runRef15x222

theorem grid : Lift.gate 227 21 17 frame split 58288
    (Carrier.stop 227 schedule gridRef15x222) = true := by decide +kernel

theorem entered : Lift.Entry rule 58288 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,42,40⟩ 226 17 58288
    (Carrier.stop 227 schedule gridRef15x222) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58288 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58288 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 181, 182, 183, 184, 185, 187, 188, 191, 196, 197, 200, 202, 205, 207, 211, 212, 216, 217, 218, 220, 221, 222, 225]

theorem transferred : RawEntry witness split 58288 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58288 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58288 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58288) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58288+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58288) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58288 frame ∧
      Highway (fun i => orbit v (58288+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x222
