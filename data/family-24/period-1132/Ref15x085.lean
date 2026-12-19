import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x085 195 0xe00f01000000000000000100000100200000000000000000000000100200300400500000000100000000100200000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 2628
#last_grid gridRef15x085 runRef15x085

namespace Ref15x085
def rule := Lift.literal 194 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 171, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 190, 191]
def split : Second.Split 13 := ⟨0,6,1,10,5,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f01000000000000000100000100200000000000000000000000100200300400500000000100000000100200000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 171, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 171, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 2628 (start 13) gridRef15x085 := runRef15x085

theorem grid : Lift.gate 195 20 13 frame split 31142
    (Carrier.stop 195 schedule gridRef15x085) = true := by decide +kernel

theorem entered : Lift.Entry rule 31142 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,31,29⟩ 194 13 31142
    (Carrier.stop 195 schedule gridRef15x085) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31142 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31142 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 171, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 190, 191]

theorem transferred : RawEntry witness split 31142 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31142 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31142 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31142) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31142+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31142) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31142 frame ∧
      Highway (fun i => orbit v (31142+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x085
