import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x041 185 0xe00000100000000000100200300000000100200300000100000000100000100200000100200000000100200300400000100200000000000000100000100200000100000000100200000100200300400000000100200000000100000100000000000000100200300000100200000000000100000000000000100200300000000000100200000100000100000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 4452
#last_grid gridRef15x041 runRef15x041

namespace Ref15x041
def rule := Lift.literal 184 [13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 94, 96, 99, 100, 101, 105, 106, 107, 108, 110, 111, 112, 115, 119, 120, 121, 122, 124, 126, 127, 130, 131, 136, 139, 140, 142, 145, 147, 148, 149, 150, 153, 158, 159, 162, 165, 167, 168, 170, 174, 175, 179, 180, 181, 183]
def split : Second.Split 13 := ⟨0,2,13,10,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,18),.west⟩
def schedule := 0xe00000100000000000100200300000000100200300000100000000100000100200000100200000000100200300400000100200000000000000100000100200000100000000100200000100200300400000000100200000000100000100000000000000100200300000100200000000000100000000000000100200300000000000100200000100000100000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 94, 96, 99, 100, 101, 105, 106, 107, 108, 110, 111, 112, 115, 119, 120, 121, 122, 124, 126, 127, 130, 131, 136, 139, 140, 142, 145, 147, 148, 149, 150, 153, 158, 159, 162, 165, 167, 168, 170, 174, 175, 179, 180, 181, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=184) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 94, 96, 99, 100, 101, 105, 106, 107, 108, 110, 111, 112, 115, 119, 120, 121, 122, 124, 126, 127, 130, 131, 136, 139, 140, 142, 145, 147, 148, 149, 150, 153, 158, 159, 162, 165, 167, 168, 170, 174, 175, 179, 180, 181, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 4452 (start 20) gridRef15x041 := runRef15x041

theorem grid : Lift.gate 185 14 20 frame split 38224
    (Carrier.stop 185 schedule gridRef15x041) = true := by decide +kernel

theorem entered : Lift.Entry rule 38224 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,28,36⟩ 184 20 38224
    (Carrier.stop 185 schedule gridRef15x041) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38224 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38224 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 94, 96, 99, 100, 101, 105, 106, 107, 108, 110, 111, 112, 115, 119, 120, 121, 122, 124, 126, 127, 130, 131, 136, 139, 140, 142, 145, 147, 148, 149, 150, 153, 158, 159, 162, 165, 167, 168, 170, 174, 175, 179, 180, 181, 183]

theorem transferred : RawEntry witness split 38224 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38224 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38224 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38224) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38224+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38224) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38224 frame ∧
      Highway (fun i => orbit v (38224+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x041
