import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x533 165 0xe00000100000100200300400000100200000100000100200000100000000000000100200000100200300400000000100200300400000000000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 4113
#last_grid gridRef15x533 runRef15x533

namespace Ref15x533
def rule := Lift.literal 164 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 148, 151, 153, 156, 161, 163]
def split : Second.Split 13 := ⟨3,2,1,7,9,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xe00000100000100200300400000100200000100000100200000100000000000000100200000100200300400000000100200300400000000000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 148, 151, 153, 156, 161, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=164) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 148, 151, 153, 156, 161, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 4113 (start 11) gridRef15x533 := runRef15x533

theorem grid : Lift.gate 165 19 11 frame split 40380
    (Carrier.stop 165 schedule gridRef15x533) = true := by decide +kernel

theorem entered : Lift.Entry rule 40380 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,33,34⟩ 164 11 40380
    (Carrier.stop 165 schedule gridRef15x533) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40380 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40380 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 145, 146, 148, 151, 153, 156, 161, 163]

theorem transferred : RawEntry witness split 40380 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40380 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40380 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40380) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40380+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40380) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40380 frame ∧
      Highway (fun i => orbit v (40380+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x533
