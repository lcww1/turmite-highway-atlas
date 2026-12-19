import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x297 205 0xe00000100000000100200000100200000000100000000100000000000100000100000100200300000100200000000100000100000100000100000100000100200000000100200000100200300400500000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 6364
#last_grid gridRef15x297 runRef15x297

namespace Ref15x297
def rule := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 160, 161, 164, 166, 168, 170, 172, 174, 175, 178, 182, 184, 186, 187, 188, 190, 191, 193, 194, 197, 200, 201, 203]
def split : Second.Split 13 := ⟨9,2,10,1,9,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000100000000100200000100200000000100000000100000000000100000100000100200300000100200000000100000100000100000100000100000100200000000100200000100200300400500000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 160, 161, 164, 166, 168, 170, 172, 174, 175, 178, 182, 184, 186, 187, 188, 190, 191, 193, 194, 197, 200, 201, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 160, 161, 164, 166, 168, 170, 172, 174, 175, 178, 182, 184, 186, 187, 188, 190, 191, 193, 194, 197, 200, 201, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 6364 (start 19) gridRef15x297 := runRef15x297

theorem grid : Lift.gate 205 13 19 frame split 46777
    (Carrier.stop 205 schedule gridRef15x297) = true := by decide +kernel

theorem entered : Lift.Entry rule 46777 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,32,31⟩ 204 19 46777
    (Carrier.stop 205 schedule gridRef15x297) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46777 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46777 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 160, 161, 164, 166, 168, 170, 172, 174, 175, 178, 182, 184, 186, 187, 188, 190, 191, 193, 194, 197, 200, 201, 203]

theorem transferred : RawEntry witness split 46777 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46777 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46777 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46777) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46777+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46777) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46777 frame ∧
      Highway (fun i => orbit v (46777+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x297
