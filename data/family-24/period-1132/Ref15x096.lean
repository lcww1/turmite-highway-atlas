import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x096 157 0xe00f00000100200000000000000100000100000100200000100000000100000100000000000000100200300400000000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 2973
#last_grid gridRef15x096 runRef15x096

namespace Ref15x096
def rule := Lift.literal 156 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 131, 132, 133, 134, 136, 138, 139, 141, 144, 146, 148, 149, 150, 151, 154]
def split : Second.Split 13 := ⟨10,5,1,0,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xe00f00000100200000000000000100000100000100200000100000000100000100000000000000100200300400000000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 131, 132, 133, 134, 136, 138, 139, 141, 144, 146, 148, 149, 150, 151, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=156) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 131, 132, 133, 134, 136, 138, 139, 141, 144, 146, 148, 149, 150, 151, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 2973 (start 23) gridRef15x096 := runRef15x096

theorem grid : Lift.gate 157 13 23 frame split 36807
    (Carrier.stop 157 schedule gridRef15x096) = true := by decide +kernel

theorem entered : Lift.Entry rule 36807 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,30,37⟩ 156 23 36807
    (Carrier.stop 157 schedule gridRef15x096) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36807 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36807 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 131, 132, 133, 134, 136, 138, 139, 141, 144, 146, 148, 149, 150, 151, 154]

theorem transferred : RawEntry witness split 36807 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36807 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36807 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36807) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36807+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36807) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36807 frame ∧
      Highway (fun i => orbit v (36807+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x096
