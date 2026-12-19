import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x362 185 0xe00000000000100200300400500600700000000000100000000100200300000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2033
#last_grid gridRef15x362 runRef15x362

namespace Ref15x362
def rule := Lift.literal 184 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 171, 172, 173, 181, 182, 183]
def split : Second.Split 13 := ⟨2,1,12,8,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xe00000000000100200300400500600700000000000100000000100200300000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 171, 172, 173, 181, 182, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=184) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 171, 172, 173, 181, 182, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 2033 (start 11) gridRef15x362 := runRef15x362

theorem grid : Lift.gate 185 19 11 frame split 28652
    (Carrier.stop 185 schedule gridRef15x362) = true := by decide +kernel

theorem entered : Lift.Entry rule 28652 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,33,33⟩ 184 11 28652
    (Carrier.stop 185 schedule gridRef15x362) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28652 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28652 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 168, 169, 171, 172, 173, 181, 182, 183]

theorem transferred : RawEntry witness split 28652 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28652 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28652 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=28652) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28652+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=28652) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28652 frame ∧
      Highway (fun i => orbit v (28652+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x362
