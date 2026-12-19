import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x057 208 0xe00000000100000100000100000100000100000100000000100200000000100000000100000100000100200300400000000100200300400000100000000100200000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 3972
#last_grid gridRef15x057 runRef15x057

namespace Ref15x057
def rule := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 175, 176, 181, 183, 185, 186, 188, 189, 192, 193, 195, 197, 199, 201, 203, 205, 206]
def split : Second.Split 13 := ⟨0,4,1,10,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00000000100000100000100000100000100000100000000100200000000100000000100000100000100200300400000000100200300400000100000000100200000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 175, 176, 181, 183, 185, 186, 188, 189, 192, 193, 195, 197, 199, 201, 203, 205, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 175, 176, 181, 183, 185, 186, 188, 189, 192, 193, 195, 197, 199, 201, 203, 205, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 3972 (start 15) gridRef15x057 := runRef15x057

theorem grid : Lift.gate 208 20 15 frame split 41026
    (Carrier.stop 208 schedule gridRef15x057) = true := by decide +kernel

theorem entered : Lift.Entry rule 41026 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,33,30⟩ 207 15 41026
    (Carrier.stop 208 schedule gridRef15x057) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41026 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41026 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 167, 168, 170, 175, 176, 181, 183, 185, 186, 188, 189, 192, 193, 195, 197, 199, 201, 203, 205, 206]

theorem transferred : RawEntry witness split 41026 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41026 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41026 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41026) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41026+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41026) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41026 frame ∧
      Highway (fun i => orbit v (41026+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x057
