import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x589 225 0xe00f01001101201300000000100000100200300000000100200300000000000100000000000000000000100200300400000100200300000100000000000000000000000000000100200300400500600000100200000000100200000100200000100000100200300000000100200300400000100000000000000000100200000100200300400000000100200300400000000000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 7820
#last_grid gridRef15x589 runRef15x589

namespace Ref15x589
def rule := Lift.literal 224 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 147, 149, 154, 155, 159, 161, 164, 167, 168, 171, 178, 179, 180, 181, 182, 183, 184, 185, 186, 188, 192, 197, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 215, 217, 218]
def split : Second.Split 13 := ⟨7,5,12,3,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-9),.east⟩
def schedule := 0xe00f01001101201300000000100000100200300000000100200300000000000100000000000000000000100200300400000100200300000100000000000000000000000000000100200300400500600000100200000000100200000100200000100000100200300000000100200300400000100000000000000000100200000100200300400000000100200300400000000000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 147, 149, 154, 155, 159, 161, 164, 167, 168, 171, 178, 179, 180, 181, 182, 183, 184, 185, 186, 188, 192, 197, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 215, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 147, 149, 154, 155, 159, 161, 164, 167, 168, 171, 178, 179, 180, 181, 182, 183, 184, 185, 186, 188, 192, 197, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 215, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 7820 (start 15) gridRef15x589 := runRef15x589

theorem grid : Lift.gate 225 22 15 frame split 60266
    (Carrier.stop 225 schedule gridRef15x589) = true := by decide +kernel

theorem entered : Lift.Entry rule 60266 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-19,38,36⟩ 224 15 60266
    (Carrier.stop 225 schedule gridRef15x589) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60266 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60266 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 147, 149, 154, 155, 159, 161, 164, 167, 168, 171, 178, 179, 180, 181, 182, 183, 184, 185, 186, 188, 192, 197, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 215, 217, 218]

theorem transferred : RawEntry witness split 60266 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60266 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60266 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60266) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60266+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60266) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60266 frame ∧
      Highway (fun i => orbit v (60266+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x589
