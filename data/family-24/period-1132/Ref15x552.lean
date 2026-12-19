import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x552 204 0xe00000000100000000100200300000000000100000000100200300400000000100200000100000000000100000000100200300400000000100200300400500600700000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 6729
#last_grid gridRef15x552 runRef15x552

namespace Ref15x552
def rule := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 167, 168, 173, 174, 176, 177, 178, 180, 183, 184, 189, 190, 192, 193, 194, 198, 199, 201, 202]
def split : Second.Split 13 := ⟨3,3,6,7,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000100000000100200300000000000100000000100200300400000000100200000100000000000100000000100200300400000000100200300400500600700000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 167, 168, 173, 174, 176, 177, 178, 180, 183, 184, 189, 190, 192, 193, 194, 198, 199, 201, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 167, 168, 173, 174, 176, 177, 178, 180, 183, 184, 189, 190, 192, 193, 194, 198, 199, 201, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 6729 (start 23) gridRef15x552 := runRef15x552

theorem grid : Lift.gate 204 13 23 frame split 53703
    (Carrier.stop 204 schedule gridRef15x552) = true := by decide +kernel

theorem entered : Lift.Entry rule 53703 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-14,36,36⟩ 203 23 53703
    (Carrier.stop 204 schedule gridRef15x552) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53703 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53703 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 167, 168, 173, 174, 176, 177, 178, 180, 183, 184, 189, 190, 192, 193, 194, 198, 199, 201, 202]

theorem transferred : RawEntry witness split 53703 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53703 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53703 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53703) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53703+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53703) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53703 frame ∧
      Highway (fun i => orbit v (53703+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x552
