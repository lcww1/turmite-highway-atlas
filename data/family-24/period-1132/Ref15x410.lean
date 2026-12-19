import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x410 242 0xe00000100000000100000000000100000100200000000000000000100000100000000000000000100000100000100200300400000100200000000000100000100200000100200300000100200300000100200000100200300400500600000000100200300400000000000100000000100200300000100200300000000100200000100200300000000000000100200000000000000000000000000100000000100200300400000100200300000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 14377
#last_grid gridRef15x410 runRef15x410

namespace Ref15x410
def rule := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 136, 137, 139, 140, 141, 142, 143, 144, 145, 146, 149, 150, 151, 152, 156, 159, 160, 164, 168, 169, 171, 172, 173, 178, 179, 186, 189, 193, 197, 200, 202, 203, 204, 207, 212, 214, 216, 217, 218, 219, 220, 222, 224, 225, 226, 227, 228, 231, 233, 234, 235, 237, 238, 240]
def split : Second.Split 13 := ⟨2,5,4,8,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000100000000100000000000100000100200000000000000000100000100000000000000000100000100000100200300400000100200000000000100000100200000100200300000100200300000100200000100200300400500600000000100200300400000000000100000000100200300000100200300000000100200000100200300000000000000100200000000000000000000000000100000000100200300400000100200300000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 136, 137, 139, 140, 141, 142, 143, 144, 145, 146, 149, 150, 151, 152, 156, 159, 160, 164, 168, 169, 171, 172, 173, 178, 179, 186, 189, 193, 197, 200, 202, 203, 204, 207, 212, 214, 216, 217, 218, 219, 220, 222, 224, 225, 226, 227, 228, 231, 233, 234, 235, 237, 238, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 136, 137, 139, 140, 141, 142, 143, 144, 145, 146, 149, 150, 151, 152, 156, 159, 160, 164, 168, 169, 171, 172, 173, 178, 179, 186, 189, 193, 197, 200, 202, 203, 204, 207, 212, 214, 216, 217, 218, 219, 220, 222, 224, 225, 226, 227, 228, 231, 233, 234, 235, 237, 238, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 14377 (start 23) gridRef15x410 := runRef15x410

theorem grid : Lift.gate 242 15 23 frame split 104671
    (Carrier.stop 242 schedule gridRef15x410) = true := by decide +kernel

theorem entered : Lift.Entry rule 104671 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,56,40⟩ 241 23 104671
    (Carrier.stop 242 schedule gridRef15x410) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104671 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104671 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 131, 136, 137, 139, 140, 141, 142, 143, 144, 145, 146, 149, 150, 151, 152, 156, 159, 160, 164, 168, 169, 171, 172, 173, 178, 179, 186, 189, 193, 197, 200, 202, 203, 204, 207, 212, 214, 216, 217, 218, 219, 220, 222, 224, 225, 226, 227, 228, 231, 233, 234, 235, 237, 238, 240]

theorem transferred : RawEntry witness split 104671 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104671 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104671 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=104671) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104671+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=104671) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104671 frame ∧
      Highway (fun i => orbit v (104671+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x410
