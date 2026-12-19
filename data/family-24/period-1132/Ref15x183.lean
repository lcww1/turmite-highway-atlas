import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x183 173 0xe00000100000000000000100000000100000100200000000100200300400000100200000100200300400500600700000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2560
#last_grid gridRef15x183 runRef15x183

namespace Ref15x183
def rule := Lift.literal 172 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 149, 152, 157, 158, 161, 163, 164, 166, 167, 168, 169, 171]
def split : Second.Split 13 := ⟨9,10,12,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xe00000100000000000000100000000100000100200000000100200300400000100200000100200300400500600700000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 149, 152, 157, 158, 161, 163, 164, 166, 167, 168, 169, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=172) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 149, 152, 157, 158, 161, 163, 164, 166, 167, 168, 169, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 2560 (start 11) gridRef15x183 := runRef15x183

theorem grid : Lift.gate 173 20 11 frame split 25502
    (Carrier.stop 173 schedule gridRef15x183) = true := by decide +kernel

theorem entered : Lift.Entry rule 25502 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,27⟩ 172 11 25502
    (Carrier.stop 173 schedule gridRef15x183) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25502 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25502 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 149, 152, 157, 158, 161, 163, 164, 166, 167, 168, 169, 171]

theorem transferred : RawEntry witness split 25502 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25502 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25502 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=25502) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25502+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=25502) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25502 frame ∧
      Highway (fun i => orbit v (25502+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x183
