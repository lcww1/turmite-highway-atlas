import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x696 215 0xe00000000000000000100200000100000000100200300400500000000100200300400000100200300400500600000100000000000000000000100000000000000100000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 8845
#last_grid gridRef15x696 runRef15x696

namespace Ref15x696
def rule := Lift.literal 214 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 177, 178, 179, 180, 181, 182, 184, 191, 196, 197, 203, 204, 206, 209, 210, 211, 212, 213]
def split : Second.Split 13 := ⟨4,1,10,6,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000000000000100200000100000000100200300400500000000100200300400000100200300400500600000100000000000000000000100000000000000100000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 177, 178, 179, 180, 181, 182, 184, 191, 196, 197, 203, 204, 206, 209, 210, 211, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 177, 178, 179, 180, 181, 182, 184, 191, 196, 197, 203, 204, 206, 209, 210, 211, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 8845 (start 22) gridRef15x696 := runRef15x696

theorem grid : Lift.gate 215 14 22 frame split 66115
    (Carrier.stop 215 schedule gridRef15x696) = true := by decide +kernel

theorem entered : Lift.Entry rule 66115 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,41,36⟩ 214 22 66115
    (Carrier.stop 215 schedule gridRef15x696) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66115 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66115 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 172, 173, 174, 175, 177, 178, 179, 180, 181, 182, 184, 191, 196, 197, 203, 204, 206, 209, 210, 211, 212, 213]

theorem transferred : RawEntry witness split 66115 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66115 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66115 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66115) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66115+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66115) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66115 frame ∧
      Highway (fun i => orbit v (66115+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x696
