import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x308 222 0xe00f00000000000100000100200300000100200000100000000000100000000100000100200000000100200000000000100000100200300400500000000000100000000000100000000100200000000100000000000100200000000000100200000100000100000000000000000100000100000100200300400000100200300000000000000000100200300000000100000100000000100200000000100200000000000000100200000000100200000100200000000100000100200000000000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 8031
#last_grid gridRef15x308 runRef15x308

namespace Ref15x308
def rule := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 95, 96, 99, 101, 102, 105, 108, 109, 112, 113, 114, 115, 118, 119, 122, 123, 125, 127, 128, 132, 133, 134, 135, 136, 140, 145, 147, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 165, 166, 167, 169, 170, 173, 174, 176, 177, 178, 180, 181, 182, 188, 190, 191, 192, 195, 196, 199, 201, 202, 204, 205, 206, 208, 211, 215, 217, 218, 219]
def split : Second.Split 13 := ⟨9,1,13,1,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000000100000100200300000100200000100000000000100000000100000100200000000100200000000000100000100200300400500000000000100000000000100000000100200000000100000000000100200000000000100200000100000100000000000000000100000100000100200300400000100200300000000000000000100200300000000100000100000000100200000000100200000000000000100200000000100200000100200000000100000100200000000000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 95, 96, 99, 101, 102, 105, 108, 109, 112, 113, 114, 115, 118, 119, 122, 123, 125, 127, 128, 132, 133, 134, 135, 136, 140, 145, 147, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 165, 166, 167, 169, 170, 173, 174, 176, 177, 178, 180, 181, 182, 188, 190, 191, 192, 195, 196, 199, 201, 202, 204, 205, 206, 208, 211, 215, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=221) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 95, 96, 99, 101, 102, 105, 108, 109, 112, 113, 114, 115, 118, 119, 122, 123, 125, 127, 128, 132, 133, 134, 135, 136, 140, 145, 147, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 165, 166, 167, 169, 170, 173, 174, 176, 177, 178, 180, 181, 182, 188, 190, 191, 192, 195, 196, 199, 201, 202, 204, 205, 206, 208, 211, 215, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 8031 (start 12) gridRef15x308 := runRef15x308

theorem grid : Lift.gate 222 13 12 frame split 60723
    (Carrier.stop 222 schedule gridRef15x308) = true := by decide +kernel

theorem entered : Lift.Entry rule 60723 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,38,35⟩ 221 12 60723
    (Carrier.stop 222 schedule gridRef15x308) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60723 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60723 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 95, 96, 99, 101, 102, 105, 108, 109, 112, 113, 114, 115, 118, 119, 122, 123, 125, 127, 128, 132, 133, 134, 135, 136, 140, 145, 147, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 165, 166, 167, 169, 170, 173, 174, 176, 177, 178, 180, 181, 182, 188, 190, 191, 192, 195, 196, 199, 201, 202, 204, 205, 206, 208, 211, 215, 217, 218, 219]

theorem transferred : RawEntry witness split 60723 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60723 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60723 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60723) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60723+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60723) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60723 frame ∧
      Highway (fun i => orbit v (60723+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x308
