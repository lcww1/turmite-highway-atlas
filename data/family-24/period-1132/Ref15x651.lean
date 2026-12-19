import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x651 223 0xe00000000100000000000000000100200300000100200300400000000100000000100200300400000100200300400500600700000100200300000100200300000100200000100000000000000000100200000000100200300400500000000000100200000000100200300400500600000100000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 27 "" 16384 13455
#last_grid gridRef15x651 runRef15x651

namespace Ref15x651
def rule := Lift.literal 222 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 171, 172, 173, 174, 175, 177, 180, 184, 188, 196, 201, 202, 204, 205, 210, 214, 215, 216, 217, 218, 220, 221]
def split : Second.Split 13 := ⟨7,1,6,3,10,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000100000000000000000100200300000100200300400000000100000000100200300400000100200300400500600700000100200300000100200300000100200000100000000000000000100200000000100200300400500000000000100200000000100200300400500600000100000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 171, 172, 173, 174, 175, 177, 180, 184, 188, 196, 201, 202, 204, 205, 210, 214, 215, 216, 217, 218, 220, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 171, 172, 173, 174, 175, 177, 180, 184, 188, 196, 201, 202, 204, 205, 210, 214, 215, 216, 217, 218, 220, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 13455 (start 27) gridRef15x651 := runRef15x651

theorem grid : Lift.gate 223 20 27 frame split 100479
    (Carrier.stop 223 schedule gridRef15x651) = true := by decide +kernel

theorem entered : Lift.Entry rule 100479 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-21,51,50⟩ 222 27 100479
    (Carrier.stop 223 schedule gridRef15x651) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100479 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100479 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 155, 156, 159, 160, 161, 167, 168, 171, 172, 173, 174, 175, 177, 180, 184, 188, 196, 201, 202, 204, 205, 210, 214, 215, 216, 217, 218, 220, 221]

theorem transferred : RawEntry witness split 100479 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100479 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100479 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100479) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100479+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100479) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100479 frame ∧
      Highway (fun i => orbit v (100479+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x651
