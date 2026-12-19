import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1343 178 0x1001100000000100200300400000100000100200300400500600000000000100200000000000000100000000000100200000000100200000100000000100200300000100200000100200300400500000100200300400500600000100000000000100200000100200000000000000100200000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 3097
#last_grid gridRef17x1343 runRef17x1343

namespace Ref17x1343
def rule := Lift.literal 177 [15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 167, 169, 174, 175]
def split : Second.Split 15 := ⟨5,13,15,7,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1001100000000100200300400000100000100200300400500600000000000100200000000000000100000000000100200000000100200000100000000100200300000100200000100200300400500000100200300400500600000100000000000100200000100200000000000000100200000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 167, 169, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=177) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 167, 169, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 3097 (start 17) gridRef17x1343 := runRef17x1343

theorem grid : Lift.gate 178 13 17 frame split 43959
    (Carrier.stop 178 schedule gridRef17x1343) = true := by decide +kernel

theorem entered : Lift.Entry rule 43959 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,36,31⟩ 177 17 43959
    (Carrier.stop 178 schedule gridRef17x1343) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43959 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43959 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 167, 169, 174, 175]

theorem transferred : RawEntry witness split 43959 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43959 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43959 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=43959) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43959+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=43959) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43959 frame ∧
      Highway (fun i => orbit v (43959+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1343
