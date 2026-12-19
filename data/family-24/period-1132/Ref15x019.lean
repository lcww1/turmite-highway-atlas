import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x019 174 0xe00000100200300000000100200000100000100000000000100000000000000000100000100200300400500000000100000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 5155
#last_grid gridRef15x019 runRef15x019

namespace Ref15x019
def rule := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 143, 144, 150, 152, 153, 154, 155, 156, 158, 159, 160, 162, 164, 167, 168, 172]
def split : Second.Split 13 := ⟨10,10,8,0,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00000100200300000000100200000100000100000000000100000000000000000100000100200300400500000000100000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 143, 144, 150, 152, 153, 154, 155, 156, 158, 159, 160, 162, 164, 167, 168, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 143, 144, 150, 152, 153, 154, 155, 156, 158, 159, 160, 162, 164, 167, 168, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 5155 (start 19) gridRef15x019 := runRef15x019

theorem grid : Lift.gate 174 13 19 frame split 41291
    (Carrier.stop 174 schedule gridRef15x019) = true := by decide +kernel

theorem entered : Lift.Entry rule 41291 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,32,32⟩ 173 19 41291
    (Carrier.stop 174 schedule gridRef15x019) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41291 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41291 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 143, 144, 150, 152, 153, 154, 155, 156, 158, 159, 160, 162, 164, 167, 168, 172]

theorem transferred : RawEntry witness split 41291 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41291 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41291 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41291) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41291+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41291) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41291 frame ∧
      Highway (fun i => orbit v (41291+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x019
