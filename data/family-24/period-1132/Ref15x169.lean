import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x169 239 0xe00000100000000100000100000100000000100000000000000000000100000000000100200000100200000000000000100200000100200300000000000100000100000000100200300000100000000000000100000100000100000000000100200300400500600000000000000000100200000000100000000100000100000000100200300400500600000100200300400000100000000000100200300400500000000100200000100000100000000000100000100200000100000100200300000100200000000100200300400000000000000000000000100000100200300000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 37 "" 16384 11473
#last_grid gridRef15x169 runRef15x169

namespace Ref15x169
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 204, 207, 208, 209, 210, 213, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 228, 230, 232, 234, 235, 237]
def split : Second.Split 13 := ⟨9,11,12,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-15),.south⟩
def schedule := 0xe00000100000000100000100000100000000100000000000000000000100000000000100200000100200000000000000100200000100200300000000000100000100000000100200300000100000000000000100000100000100000000000100200300400500600000000000000000100200000000100000000100000100000000100200300400500600000100200300400000100000000000100200300400500000000100200000100000100000000000100000100200000100000100200300000100200000000100200300400000000000000000000000100000100200300000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 204, 207, 208, 209, 210, 213, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 228, 230, 232, 234, 235, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 204, 207, 208, 209, 210, 213, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 228, 230, 232, 234, 235, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 11473 (start 37) gridRef15x169 := runRef15x169

theorem grid : Lift.gate 239 13 37 frame split 93643
    (Carrier.stop 239 schedule gridRef15x169) = true := by decide +kernel

theorem entered : Lift.Entry rule 93643 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-33,-16,48,46⟩ 238 37 93643
    (Carrier.stop 239 schedule gridRef15x169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93643 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93643 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 89, 93, 95, 96, 97, 98, 99, 100, 101, 106, 107, 110, 114, 116, 119, 121, 122, 123, 125, 127, 130, 131, 137, 138, 139, 141, 146, 153, 154, 156, 158, 159, 161, 162, 165, 166, 167, 168, 169, 176, 177, 178, 180, 182, 184, 185, 186, 187, 189, 193, 194, 196, 198, 199, 200, 204, 207, 208, 209, 210, 213, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 228, 230, 232, 234, 235, 237]

theorem transferred : RawEntry witness split 93643 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93643 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93643 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93643) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93643+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93643) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93643 frame ∧
      Highway (fun i => orbit v (93643+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x169
