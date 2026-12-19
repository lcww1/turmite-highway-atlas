import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x557 235 0xe00f01001101201301401500000000000100000000100000100200000000000100000100200000100000000100200000100000000100000000100200300000000000100200000000100200000100000100200000100200000100200000100200000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 12829
#last_grid gridRef15x557 runRef15x557

namespace Ref15x557
def rule := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 191, 192, 193, 197, 198, 200, 201, 203, 206, 207, 209, 212, 214, 215, 216, 219, 221, 222, 224, 225, 226]
def split : Second.Split 13 := ⟨7,8,2,3,3,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f01001101201301401500000000000100000000100000100200000000000100000100200000100000000100200000100000000100000000100200300000000000100200000000100200000100000100200000100200000100200000100200000100000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 191, 192, 193, 197, 198, 200, 201, 203, 206, 207, 209, 212, 214, 215, 216, 219, 221, 222, 224, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 191, 192, 193, 197, 198, 200, 201, 203, 206, 207, 209, 212, 214, 215, 216, 219, 221, 222, 224, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 12829 (start 24) gridRef15x557 := runRef15x557

theorem grid : Lift.gate 235 18 24 frame split 95415
    (Carrier.stop 235 schedule gridRef15x557) = true := by decide +kernel

theorem entered : Lift.Entry rule 95415 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-17,42,51⟩ 234 24 95415
    (Carrier.stop 235 schedule gridRef15x557) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95415 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95415 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 170, 173, 176, 179, 182, 184, 187, 188, 191, 192, 193, 197, 198, 200, 201, 203, 206, 207, 209, 212, 214, 215, 216, 219, 221, 222, 224, 225, 226]

theorem transferred : RawEntry witness split 95415 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95415 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95415 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95415) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95415+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95415) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95415 frame ∧
      Highway (fun i => orbit v (95415+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x557
