import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder078 128 0xa00b00000100000100000100200000100000100000000000000100000100000000100200300000100200300400000100200000000000000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 3249
#last_grid gridOrder078 runOrder078

namespace Order078
def rule := Lift.literal 127 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 93, 94, 97, 102, 106, 107, 109, 111, 112, 113, 114, 116, 118, 121, 123, 125]
def split : Second.Split 9 := ⟨0,7,8,6,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00000100000100000100200000100000100000000000000100000100000000100200300000100200300400000100200000000000000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 93, 94, 97, 102, 106, 107, 109, 111, 112, 113, 114, 116, 118, 121, 123, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=127) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 93, 94, 97, 102, 106, 107, 109, 111, 112, 113, 114, 116, 118, 121, 123, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 3249 (start 16) gridOrder078 := runOrder078

theorem grid : Lift.gate 128 14 16 frame split 27183
    (Carrier.stop 128 schedule gridOrder078) = true := by decide +kernel

theorem entered : Lift.Entry rule 27183 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-13,33,30⟩ 127 16 27183
    (Carrier.stop 128 schedule gridOrder078) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27183 ≤ 127 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27183 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 125 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 93, 94, 97, 102, 106, 107, 109, 111, 112, 113, 114, 116, 118, 121, 123, 125]

theorem transferred : RawEntry witness split 27183 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27183 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27183 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27183) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27183+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27183) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 127 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27183 frame ∧
      Highway (fun i => orbit v (27183+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=127) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order078
