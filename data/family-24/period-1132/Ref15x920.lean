import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x920 232 0xe00f00000000100000000100000000100200300000000000000100000100200000100200300400000000100200300400000100000000000100000100200000000100000000100200000000000000000100200000000100200300400000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 10477
#last_grid gridRef15x920 runRef15x920

namespace Ref15x920
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 213, 215, 216, 217, 218, 222, 223, 225, 226, 228, 229]
def split : Second.Split 13 := ⟨5,5,10,5,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f00000000100000000100000000100200300000000000000100000100200000100200300400000000100200300400000100000000000100000100200000000100000000100200000000000000000100200000000100200300400000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 213, 215, 216, 217, 218, 222, 223, 225, 226, 228, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 213, 215, 216, 217, 218, 222, 223, 225, 226, 228, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 10477 (start 23) gridRef15x920 := runRef15x920

theorem grid : Lift.gate 232 14 23 frame split 76215
    (Carrier.stop 232 schedule gridRef15x920) = true := by decide +kernel

theorem entered : Lift.Entry rule 76215 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,49,35⟩ 231 23 76215
    (Carrier.stop 232 schedule gridRef15x920) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76215 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76215 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 175, 176, 179, 180, 181, 182, 183, 186, 187, 189, 190, 193, 195, 196, 197, 199, 204, 205, 210, 213, 215, 216, 217, 218, 222, 223, 225, 226, 228, 229]

theorem transferred : RawEntry witness split 76215 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76215 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76215 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76215) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76215+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76215) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76215 frame ∧
      Highway (fun i => orbit v (76215+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x920
