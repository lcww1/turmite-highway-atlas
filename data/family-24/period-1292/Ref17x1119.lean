import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1119 198 0x1000000000100200300000100000100200000100000100000100000100200300000000000100200300400000000100000000000100200300400000000000000100000000100000100200300400000000100000000000000000000100000100000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 4668
#last_grid gridRef17x1119 runRef17x1119

namespace Ref17x1119
def rule := Lift.literal 197 [15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 175, 176, 180, 182, 184, 186, 189, 191, 195, 196]
def split : Second.Split 15 := ⟨4,13,15,8,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,8),.west⟩
def schedule := 0x1000000000100200300000100000100200000100000100000100000100200300000000000100200300400000000100000000000100200300400000000000000100000000100000100200300400000000100000000000000000000100000100000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 175, 176, 180, 182, 184, 186, 189, 191, 195, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=197) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 175, 176, 180, 182, 184, 186, 189, 191, 195, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 4668 (start 25) gridRef17x1119 := runRef17x1119

theorem grid : Lift.gate 198 18 25 frame split 47672
    (Carrier.stop 198 schedule gridRef17x1119) = true := by decide +kernel

theorem entered : Lift.Entry rule 47672 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,38,30⟩ 197 25 47672
    (Carrier.stop 198 schedule gridRef17x1119) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47672 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47672 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 175, 176, 180, 182, 184, 186, 189, 191, 195, 196]

theorem transferred : RawEntry witness split 47672 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47672 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47672 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=47672) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47672+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=47672) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47672 frame ∧
      Highway (fun i => orbit v (47672+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1119
