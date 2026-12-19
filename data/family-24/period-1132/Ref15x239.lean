import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x239 240 0xe00f00000100200000100000100000000000000000000000100000100200300400000000000100200000100000100200300000000000000100000100000000100200000000100000100000000100000100000100000100200000000100000100000000100200000100000000000100200300400500600000100000000100200300400000100000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 5538
#last_grid gridRef15x239 runRef15x239

namespace Ref15x239
def rule := Lift.literal 239 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 183, 185, 187, 189, 190, 192, 194, 195, 198, 199, 201, 203, 204, 205, 206, 210, 212, 215, 216, 217, 222, 224, 225, 226, 227, 228, 229, 230, 232, 234, 237]
def split : Second.Split 13 := ⟨1,5,1,9,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f00000100200000100000100000000000000000000000100000100200300400000000000100200000100000100200300000000000000100000100000000100200000000100000100000000100000100000100000100200000000100000100000000100200000100000000000100200300400500600000100000000100200300400000100000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 183, 185, 187, 189, 190, 192, 194, 195, 198, 199, 201, 203, 204, 205, 206, 210, 212, 215, 216, 217, 222, 224, 225, 226, 227, 228, 229, 230, 232, 234, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=239) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 183, 185, 187, 189, 190, 192, 194, 195, 198, 199, 201, 203, 204, 205, 206, 210, 212, 215, 216, 217, 222, 224, 225, 226, 227, 228, 229, 230, 232, 234, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 5538 (start 12) gridRef15x239 := runRef15x239

theorem grid : Lift.gate 240 20 12 frame split 45942
    (Carrier.stop 240 schedule gridRef15x239) = true := by decide +kernel

theorem entered : Lift.Entry rule 45942 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,38,35⟩ 239 12 45942
    (Carrier.stop 240 schedule gridRef15x239) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45942 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45942 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 152, 157, 158, 160, 167, 168, 169, 171, 174, 175, 177, 179, 180, 183, 185, 187, 189, 190, 192, 194, 195, 198, 199, 201, 203, 204, 205, 206, 210, 212, 215, 216, 217, 222, 224, 225, 226, 227, 228, 229, 230, 232, 234, 237]

theorem transferred : RawEntry witness split 45942 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45942 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45942 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45942) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45942+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45942) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45942 frame ∧
      Highway (fun i => orbit v (45942+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x239
