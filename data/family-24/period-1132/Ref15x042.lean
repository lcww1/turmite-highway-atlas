import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x042 178 0xe00000000100200300400000100000000100200300400500600000100200000000000000000000100200000100000000100200300400500600000000100000000000000100000100000000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 4590
#last_grid gridRef15x042 runRef15x042

namespace Ref15x042
def rule := Lift.literal 177 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 167, 168, 170, 175, 176]
def split : Second.Split 13 := ⟨10,8,13,0,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xe00000000100200300400000100000000100200300400500600000100200000000000000000000100200000100000000100200300400500600000000100000000000000100000100000000000100200300400000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 167, 168, 170, 175, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 167, 168, 170, 175, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4590 (start 21) gridRef15x042 := runRef15x042

theorem grid : Lift.gate 178 22 21 frame split 38109
    (Carrier.stop 178 schedule gridRef15x042) = true := by decide +kernel

theorem entered : Lift.Entry rule 38109 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,34,32⟩ 177 21 38109
    (Carrier.stop 178 schedule gridRef15x042) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38109 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38109 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 127, 128, 129, 131, 133, 134, 135, 136, 138, 139, 146, 147, 149, 152, 153, 154, 155, 156, 157, 160, 167, 168, 170, 175, 176]

theorem transferred : RawEntry witness split 38109 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38109 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38109 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38109) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38109+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38109) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38109 frame ∧
      Highway (fun i => orbit v (38109+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x042
