import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x394 224 0xe00000100000100000000000100200300400000000100200000000100000000000000000000100200000000000000100200000100000000100200000100000000100200300400000000000000100000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10021
#last_grid gridRef15x394 runRef15x394

namespace Ref15x394
def rule := Lift.literal 223 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 181, 182, 184, 187, 188, 190, 193, 194, 195, 196, 199, 200, 201, 202, 203, 204, 206, 207, 210, 211, 216, 217, 218, 220, 222]
def split : Second.Split 13 := ⟨2,4,2,8,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100000100000000000100200300400000000100200000000100000000000000000000100200000000000000100200000100000000100200000100000000100200300400000000000000100000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 181, 182, 184, 187, 188, 190, 193, 194, 195, 196, 199, 200, 201, 202, 203, 204, 206, 207, 210, 211, 216, 217, 218, 220, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=223) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 181, 182, 184, 187, 188, 190, 193, 194, 195, 196, 199, 200, 201, 202, 203, 204, 206, 207, 210, 211, 216, 217, 218, 220, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 10021 (start 17) gridRef15x394 := runRef15x394

theorem grid : Lift.gate 224 21 17 frame split 72171
    (Carrier.stop 224 schedule gridRef15x394) = true := by decide +kernel

theorem entered : Lift.Entry rule 72171 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,34,44⟩ 223 17 72171
    (Carrier.stop 224 schedule gridRef15x394) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72171 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72171 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 181, 182, 184, 187, 188, 190, 193, 194, 195, 196, 199, 200, 201, 202, 203, 204, 206, 207, 210, 211, 216, 217, 218, 220, 222]

theorem transferred : RawEntry witness split 72171 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72171 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72171 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72171) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72171+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72171) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72171 frame ∧
      Highway (fun i => orbit v (72171+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x394
