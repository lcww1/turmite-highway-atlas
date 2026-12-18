import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder092 152 0xa00000000000100000100200000000100000100200300000000000100200300400500600000100000000000000000000000000100200000000100200300400000100000100000000100200300400000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 27 "" 16384 4845
#last_grid gridOrder092 runOrder092

namespace Order092
def rule := Lift.literal 151 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 104, 105, 107, 109, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 127, 134, 135, 136, 140, 142, 143, 146, 148, 149, 150]
def split : Second.Split 9 := ⟨1,1,2,5,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xa00000000000100000100200000000100000100200300000000000100200300400500600000100000000000000000000000000100200000000100200300400000100000100000000100200300400000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 104, 105, 107, 109, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 127, 134, 135, 136, 140, 142, 143, 146, 148, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=151) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 104, 105, 107, 109, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 127, 134, 135, 136, 140, 142, 143, 146, 148, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4845 (start 27) gridOrder092 := runOrder092

theorem grid : Lift.gate 152 13 27 frame split 40767
    (Carrier.stop 152 schedule gridOrder092) = true := by decide +kernel

theorem entered : Lift.Entry rule 40767 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-14,44,29⟩ 151 27 40767
    (Carrier.stop 152 schedule gridOrder092) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40767 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40767 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 104, 105, 107, 109, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125, 127, 134, 135, 136, 140, 142, 143, 146, 148, 149, 150]

theorem transferred : RawEntry witness split 40767 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40767 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40767 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=40767) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40767+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=40767) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40767 frame ∧
      Highway (fun i => orbit v (40767+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order092
