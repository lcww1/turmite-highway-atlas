import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x221 221 0xe00000000100200300000000000100200000000000000100000100200000000100200000100200000000100200000000000100200000100000100000000000000100000100200300000000100200000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 14958
#last_grid gridRef15x221 runRef15x221

namespace Ref15x221
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 193, 194, 197, 200, 201, 204, 206, 207, 208, 209, 212, 213, 214, 218, 219]
def split : Second.Split 13 := ⟨1,3,11,9,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-14),.south⟩
def schedule := 0xe00000000100200300000000000100200000000000000100000100200000000100200000100200000000100200000000000100200000100000100000000000000100000100200300000000100200000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 193, 194, 197, 200, 201, 204, 206, 207, 208, 209, 212, 213, 214, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 193, 194, 197, 200, 201, 204, 206, 207, 208, 209, 212, 213, 214, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 14958 (start 20) gridRef15x221 := runRef15x221

theorem grid : Lift.gate 221 17 20 frame split 113433
    (Carrier.stop 221 schedule gridRef15x221) = true := by decide +kernel

theorem entered : Lift.Entry rule 113433 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,45,51⟩ 220 20 113433
    (Carrier.stop 221 schedule gridRef15x221) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 113433 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 113433 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 171, 172, 176, 178, 179, 180, 181, 183, 185, 188, 189, 190, 193, 194, 197, 200, 201, 204, 206, 207, 208, 209, 212, 213, 214, 218, 219]

theorem transferred : RawEntry witness split 113433 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 113433 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 113433 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=113433) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (113433+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=113433) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 113433 frame ∧
      Highway (fun i => orbit v (113433+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x221
