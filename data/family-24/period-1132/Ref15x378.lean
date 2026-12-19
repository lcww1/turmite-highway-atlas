import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x378 179 0xe00f01001100000000000100200000000000000100200000100000000100200000000000000000000100200000100000000100200300400500600000000100000000000000100000100000000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 4109
#last_grid gridRef15x378 runRef15x378

namespace Ref15x378
def rule := Lift.literal 178 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 163, 166, 167, 168, 169, 172, 173, 174]
def split : Second.Split 13 := ⟨2,3,0,8,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xe00f01001100000000000100200000000000000100200000100000000100200000000000000000000100200000100000000100200300400500600000000100000000000000100000100000000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 163, 166, 167, 168, 169, 172, 173, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=178) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 163, 166, 167, 168, 169, 172, 173, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 4109 (start 21) gridRef15x378 := runRef15x378

theorem grid : Lift.gate 179 23 21 frame split 33691
    (Carrier.stop 179 schedule gridRef15x378) = true := by decide +kernel

theorem entered : Lift.Entry rule 33691 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,34,29⟩ 178 21 33691
    (Carrier.stop 179 schedule gridRef15x378) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33691 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33691 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 163, 166, 167, 168, 169, 172, 173, 174]

theorem transferred : RawEntry witness split 33691 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33691 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33691 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=33691) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33691+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=33691) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33691 frame ∧
      Highway (fun i => orbit v (33691+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x378
