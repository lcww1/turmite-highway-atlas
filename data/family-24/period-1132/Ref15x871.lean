import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x871 236 0xe00000000000100200300000000100200300000100200000000000100000000000100200300000100200300000100200300000000100000000100200000100200300400500600000000000000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 8363
#last_grid gridRef15x871 runRef15x871

namespace Ref15x871
def rule := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 206, 210, 214, 215, 216, 218, 219, 220, 223, 227, 228, 232, 233, 234]
def split : Second.Split 13 := ⟨5,9,10,5,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000000100200300000000100200300000100200000000000100000000000100200300000100200300000100200300000000100000000100200000100200300400500600000000000000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 206, 210, 214, 215, 216, 218, 219, 220, 223, 227, 228, 232, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=235) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 206, 210, 214, 215, 216, 218, 219, 220, 223, 227, 228, 232, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 8363 (start 19) gridRef15x871 := runRef15x871

theorem grid : Lift.gate 236 14 19 frame split 63647
    (Carrier.stop 236 schedule gridRef15x871) = true := by decide +kernel

theorem entered : Lift.Entry rule 63647 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-15,39,35⟩ 235 19 63647
    (Carrier.stop 236 schedule gridRef15x871) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63647 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63647 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 206, 210, 214, 215, 216, 218, 219, 220, 223, 227, 228, 232, 233, 234]

theorem transferred : RawEntry witness split 63647 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63647 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63647 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63647) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63647+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63647) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63647 frame ∧
      Highway (fun i => orbit v (63647+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x871
