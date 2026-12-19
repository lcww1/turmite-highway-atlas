import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x534 245 0xe00f01000000100000000100000000000100000100000000000100200300000000000000100000000000100200300000000100200000100000000100200000100000000000000100200300400500600000000000000100000100200300400500600000000100000100200300000000100200000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 14907
#last_grid gridRef15x534 runRef15x534

namespace Ref15x534
def rule := Lift.literal 244 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 186, 188, 189, 190, 191, 198, 199, 200, 201, 203, 206, 207, 209, 212, 213, 217, 218, 219, 221, 222, 223, 224, 228, 229, 230, 232, 234, 235, 236, 238, 239, 241]
def split : Second.Split 13 := ⟨3,2,2,7,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xe00f01000000100000000100000000000100000100000000000100200300000000000000100000000000100200300000000100200000100000000100200000100000000000000100200300400500600000000000000100000100200300400500600000000100000100200300000000100200000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 186, 188, 189, 190, 191, 198, 199, 200, 201, 203, 206, 207, 209, 212, 213, 217, 218, 219, 221, 222, 223, 224, 228, 229, 230, 232, 234, 235, 236, 238, 239, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 186, 188, 189, 190, 191, 198, 199, 200, 201, 203, 206, 207, 209, 212, 213, 217, 218, 219, 221, 222, 223, 224, 228, 229, 230, 232, 234, 235, 236, 238, 239, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 14907 (start 19) gridRef15x534 := runRef15x534

theorem grid : Lift.gate 245 23 19 frame split 103643
    (Carrier.stop 245 schedule gridRef15x534) = true := by decide +kernel

theorem entered : Lift.Entry rule 103643 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-24,39,55⟩ 244 19 103643
    (Carrier.stop 245 schedule gridRef15x534) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103643 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103643 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 186, 188, 189, 190, 191, 198, 199, 200, 201, 203, 206, 207, 209, 212, 213, 217, 218, 219, 221, 222, 223, 224, 228, 229, 230, 232, 234, 235, 236, 238, 239, 241]

theorem transferred : RawEntry witness split 103643 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103643 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103643 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=103643) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103643+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=103643) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103643 frame ∧
      Highway (fun i => orbit v (103643+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x534
