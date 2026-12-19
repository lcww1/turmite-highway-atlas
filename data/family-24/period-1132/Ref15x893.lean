import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x893 243 0xe00000000100200300000100000000000100000100000000000100000100000000000100200300400000100200300400500600700800000000000100000000000000100200000100000100200000100000100200300000000000100000000000100200000000000000100000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 35 "" 16384 19733
#last_grid gridRef15x893 runRef15x893

namespace Ref15x893
def rule := Lift.literal 242 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 179, 180, 181, 183, 184, 185, 189, 191, 194, 196, 199, 200, 201, 202, 204, 205, 206, 215, 220, 221, 222, 224, 226, 227, 228, 230, 232, 233, 234, 236, 240, 241]
def split : Second.Split 13 := ⟨5,8,2,5,3,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000000100200300000100000000000100000100000000000100000100000000000100200300400000100200300400500600700800000000000100000000000000100200000100000100200000100000100200300000000000100000000000100200000000000000100000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 179, 180, 181, 183, 184, 185, 189, 191, 194, 196, 199, 200, 201, 202, 204, 205, 206, 215, 220, 221, 222, 224, 226, 227, 228, 230, 232, 233, 234, 236, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=242) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 179, 180, 181, 183, 184, 185, 189, 191, 194, 196, 199, 200, 201, 202, 204, 205, 206, 215, 220, 221, 222, 224, 226, 227, 228, 230, 232, 233, 234, 236, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 19733 (start 35) gridRef15x893 := runRef15x893

theorem grid : Lift.gate 243 21 35 frame split 147711
    (Carrier.stop 243 schedule gridRef15x893) = true := by decide +kernel

theorem entered : Lift.Entry rule 147711 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-20,58,55⟩ 242 35 147711
    (Carrier.stop 243 schedule gridRef15x893) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 147711 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 147711 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 173, 174, 175, 176, 179, 180, 181, 183, 184, 185, 189, 191, 194, 196, 199, 200, 201, 202, 204, 205, 206, 215, 220, 221, 222, 224, 226, 227, 228, 230, 232, 233, 234, 236, 240, 241]

theorem transferred : RawEntry witness split 147711 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 147711 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 147711 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=147711) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (147711+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=147711) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 147711 frame ∧
      Highway (fun i => orbit v (147711+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x893
