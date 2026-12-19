import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x838 213 0xe00000100000000000000000100000100200000000000100000100000000100200300000100000000000000100000100000100000000000100200300400500600000000000000000100200000000100000000100000100000000100200300400500600000100200300400000100000000000100200300400500000000100200000100000100000000000100000100200000100000100200300000100200000000100200300400000000000000000000000100000100200300000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 30 "" 16384 6995
#last_grid gridRef15x838 runRef15x838

namespace Ref15x838
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 203, 205, 206, 207, 208, 209, 211]
def split : Second.Split 13 := ⟨4,11,12,6,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-15),.south⟩
def schedule := 0xe00000100000000000000000100000100200000000000100000100000000100200300000100000000000000100000100000100000000000100200300400500600000000000000000100200000000100000000100000100000000100200300400500600000100200300400000100000000000100200300400500000000100200000100000100000000000100000100200000100000100200300000100200000000100200300400000000000000000000000100000100200300000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 203, 205, 206, 207, 208, 209, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 203, 205, 206, 207, 208, 209, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 6995 (start 30) gridRef15x838 := runRef15x838

theorem grid : Lift.gate 213 13 30 frame split 58991
    (Carrier.stop 213 schedule gridRef15x838) = true := by decide +kernel

theorem entered : Lift.Entry rule 58991 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-16,41,39⟩ 212 30 58991
    (Carrier.stop 213 schedule gridRef15x838) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58991 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58991 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 203, 205, 206, 207, 208, 209, 211]

theorem transferred : RawEntry witness split 58991 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58991 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58991 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58991) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58991+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58991) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58991 frame ∧
      Highway (fun i => orbit v (58991+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x838
