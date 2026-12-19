import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x726 219 0xe00f00000000100000000000000100000100000100200000100000100200000100000000100200000100200300400500000100000100000100000000100000100000000100200000100000000000100200300400500600000100000000100200300400000100000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 6940
#last_grid gridRef15x726 runRef15x726

namespace Ref15x726
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 182, 184, 186, 192, 195, 196, 198, 201, 203, 206, 208, 210, 211, 212, 213, 215, 216]
def split : Second.Split 13 := ⟨6,8,1,4,3,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f00000000100000000000000100000100000100200000100000100200000100000000100200000100200300400500000100000100000100000000100000100000000100200000100000000000100200300400500600000100000000100200300400000100000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 182, 184, 186, 192, 195, 196, 198, 201, 203, 206, 208, 210, 211, 212, 213, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 182, 184, 186, 192, 195, 196, 198, 201, 203, 206, 208, 210, 211, 212, 213, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 6940 (start 16) gridRef15x726 := runRef15x726

theorem grid : Lift.gate 219 20 16 frame split 60278
    (Carrier.stop 219 schedule gridRef15x726) = true := by decide +kernel

theorem entered : Lift.Entry rule 60278 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,42,39⟩ 218 16 60278
    (Carrier.stop 219 schedule gridRef15x726) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60278 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60278 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 182, 184, 186, 192, 195, 196, 198, 201, 203, 206, 208, 210, 211, 212, 213, 215, 216]

theorem transferred : RawEntry witness split 60278 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60278 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60278 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60278) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60278+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60278) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60278 frame ∧
      Highway (fun i => orbit v (60278+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x726
