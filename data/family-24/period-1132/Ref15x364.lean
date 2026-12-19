import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x364 245 0xe00000000100200000100000000000000000000000000000000000000100200000000000000100200000100200000000000000100000000000000100000100200000100000100200300000100000000100200000100000100000000000100200000000100000000000000000100200300000000100200300400500000000000100200000100200000000100200300400000000100200000000100000100000100000000100000000100200000000100000000100000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 9443
#last_grid gridRef15x364 runRef15x364

namespace Ref15x364
def rule := Lift.literal 244 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 127, 129, 130, 133, 134, 136, 137, 139, 141, 143, 144, 147, 148, 153, 154, 157, 160, 161, 162, 168, 169, 173, 174, 175, 176, 177, 179, 180, 183, 184, 185, 187, 189, 192, 193, 195, 199, 201, 204, 206, 207, 208, 209, 211, 212, 213, 214, 217, 220, 221, 222, 223, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 239, 242, 243]
def split : Second.Split 13 := ⟨8,9,13,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000000100200000100000000000000000000000000000000000000100200000000000000100200000100200000000000000100000000000000100000100200000100000100200300000100000000100200000100000100000000000100200000000100000000000000000100200300000000100200300400500000000000100200000100200000000100200300400000000100200000000100000100000100000000100000000100200000000100000000100000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 127, 129, 130, 133, 134, 136, 137, 139, 141, 143, 144, 147, 148, 153, 154, 157, 160, 161, 162, 168, 169, 173, 174, 175, 176, 177, 179, 180, 183, 184, 185, 187, 189, 192, 193, 195, 199, 201, 204, 206, 207, 208, 209, 211, 212, 213, 214, 217, 220, 221, 222, 223, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 239, 242, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 127, 129, 130, 133, 134, 136, 137, 139, 141, 143, 144, 147, 148, 153, 154, 157, 160, 161, 162, 168, 169, 173, 174, 175, 176, 177, 179, 180, 183, 184, 185, 187, 189, 192, 193, 195, 199, 201, 204, 206, 207, 208, 209, 211, 212, 213, 214, 217, 220, 221, 222, 223, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 239, 242, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 9443 (start 19) gridRef15x364 := runRef15x364

theorem grid : Lift.gate 245 18 19 frame split 85183
    (Carrier.stop 245 schedule gridRef15x364) = true := by decide +kernel

theorem entered : Lift.Entry rule 85183 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-23,44,46⟩ 244 19 85183
    (Carrier.stop 245 schedule gridRef15x364) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85183 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85183 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 126, 127, 129, 130, 133, 134, 136, 137, 139, 141, 143, 144, 147, 148, 153, 154, 157, 160, 161, 162, 168, 169, 173, 174, 175, 176, 177, 179, 180, 183, 184, 185, 187, 189, 192, 193, 195, 199, 201, 204, 206, 207, 208, 209, 211, 212, 213, 214, 217, 220, 221, 222, 223, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 239, 242, 243]

theorem transferred : RawEntry witness split 85183 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85183 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85183 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85183) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85183+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=85183) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85183 frame ∧
      Highway (fun i => orbit v (85183+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x364
