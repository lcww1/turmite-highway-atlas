import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x055 161 0xe00f01000000000100000000000000100200300400000000100200300400500000100200000100200300000000100000000000100200300000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 3466
#last_grid gridRef15x055 runRef15x055

namespace Ref15x055
def rule := Lift.literal 160 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 146, 151, 152, 153, 154, 156, 157]
def split : Second.Split 13 := ⟨0,3,13,10,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xe00f01000000000100000000000000100200300400000000100200300400500000100200000100200300000000100000000000100200300000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 146, 151, 152, 153, 154, 156, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=160) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 146, 151, 152, 153, 154, 156, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 3466 (start 24) gridRef15x055 := runRef15x055

theorem grid : Lift.gate 161 18 24 frame split 32161
    (Carrier.stop 161 schedule gridRef15x055) = true := by decide +kernel

theorem entered : Lift.Entry rule 32161 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-12,32,28⟩ 160 24 32161
    (Carrier.stop 161 schedule gridRef15x055) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32161 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32161 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 145, 146, 151, 152, 153, 154, 156, 157]

theorem transferred : RawEntry witness split 32161 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32161 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32161 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32161) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32161+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32161) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32161 frame ∧
      Highway (fun i => orbit v (32161+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x055
