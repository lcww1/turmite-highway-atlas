import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x113 212 0xe00000100200000000000100200000100000000100000100000100000000100000000000000000000100200300400500000100000000100000000000000100200300400500000100200000100200300000000100000100000100000000000000100200000000100000100200300400000000100000100000100200000100000000100200000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 6361
#last_grid gridRef15x113 runRef15x113

namespace Ref15x113
def rule := Lift.literal 211 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 185, 186, 187, 188, 189, 190, 192, 193, 195, 197, 199, 200, 202, 205, 206, 207, 210]
def split : Second.Split 13 := ⟨0,8,1,10,3,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xe00000100200000000000100200000100000000100000100000100000000100000000000000000000100200300400500000100000000100000000000000100200300400500000100200000100200300000000100000100000100000000000000100200000000100000100200300400000000100000100000100200000100000000100200000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 185, 186, 187, 188, 189, 190, 192, 193, 195, 197, 199, 200, 202, 205, 206, 207, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 185, 186, 187, 188, 189, 190, 192, 193, 195, 197, 199, 200, 202, 205, 206, 207, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 6361 (start 14) gridRef15x113 := runRef15x113

theorem grid : Lift.gate 212 21 14 frame split 51348
    (Carrier.stop 212 schedule gridRef15x113) = true := by decide +kernel

theorem entered : Lift.Entry rule 51348 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,39,37⟩ 211 14 51348
    (Carrier.stop 212 schedule gridRef15x113) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51348 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51348 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 126, 127, 129, 132, 134, 136, 137, 142, 144, 145, 148, 149, 150, 151, 153, 155, 157, 158, 162, 165, 171, 172, 173, 174, 176, 177, 179, 185, 186, 187, 188, 189, 190, 192, 193, 195, 197, 199, 200, 202, 205, 206, 207, 210]

theorem transferred : RawEntry witness split 51348 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51348 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51348 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51348) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51348+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=51348) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51348 frame ∧
      Highway (fun i => orbit v (51348+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x113
