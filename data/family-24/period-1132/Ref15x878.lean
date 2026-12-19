import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x878 214 0xe00000000000100000100000100000100200300000000000000000000100000000100200300400500000100200300000100200300400000100200300400000100200300000100200300000100000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 11343
#last_grid gridRef15x878 runRef15x878

namespace Ref15x878
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 206, 208, 210, 211, 212]
def split : Second.Split 13 := ⟨5,9,3,5,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xe00000000000100000100000100000100200300000000000000000000100000000100200300400500000100200300000100200300400000100200300400000100200300000100200300000100000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 206, 208, 210, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 206, 208, 210, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 11343 (start 20) gridRef15x878 := runRef15x878

theorem grid : Lift.gate 214 13 20 frame split 88771
    (Carrier.stop 214 schedule gridRef15x878) = true := by decide +kernel

theorem entered : Lift.Entry rule 88771 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-16,39,47⟩ 213 20 88771
    (Carrier.stop 214 schedule gridRef15x878) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88771 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88771 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 172, 177, 182, 186, 192, 193, 195, 196, 197, 198, 199, 200, 204, 206, 208, 210, 211, 212]

theorem transferred : RawEntry witness split 88771 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88771 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88771 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=88771) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88771+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=88771) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88771 frame ∧
      Highway (fun i => orbit v (88771+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x878
