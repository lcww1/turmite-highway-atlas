import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x665 239 0xe00000000100000000000100200000100000100200300000000000000000100000100200300000100000100000000000000100200000000100000000000100000000100000000000000100000100000000000000000000100000100000100200000100200000100000000100000000000000100000100000000100000100200300000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 33 "" 16384 20321
#last_grid gridRef15x665 runRef15x665

namespace Ref15x665
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 163, 164, 165, 166, 168, 169, 171, 174, 177, 179, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 213, 217, 219, 220, 221, 222, 223, 227, 229, 232, 233, 234, 236, 237]
def split : Second.Split 13 := ⟨7,0,6,3,11,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xe00000000100000000000100200000100000100200300000000000000000100000100200300000100000100000000000000100200000000100000000000100000000100000000000000100000100000000000000000000100000100000100200000100200000100000000100000000000000100000100000000100000100200300000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 163, 164, 165, 166, 168, 169, 171, 174, 177, 179, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 213, 217, 219, 220, 221, 222, 223, 227, 229, 232, 233, 234, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 163, 164, 165, 166, 168, 169, 171, 174, 177, 179, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 213, 217, 219, 220, 221, 222, 223, 227, 229, 232, 233, 234, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 20321 (start 33) gridRef15x665 := runRef15x665

theorem grid : Lift.gate 239 15 33 frame split 133675
    (Carrier.stop 239 schedule gridRef15x665) = true := by decide +kernel

theorem entered : Lift.Entry rule 133675 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-18,55,50⟩ 238 33 133675
    (Carrier.stop 239 schedule gridRef15x665) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 133675 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 133675 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 159, 161, 163, 164, 165, 166, 168, 169, 171, 174, 177, 179, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 198, 199, 200, 202, 203, 206, 207, 208, 209, 211, 213, 217, 219, 220, 221, 222, 223, 227, 229, 232, 233, 234, 236, 237]

theorem transferred : RawEntry witness split 133675 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 133675 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 133675 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=133675) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (133675+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=133675) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 133675 frame ∧
      Highway (fun i => orbit v (133675+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x665
