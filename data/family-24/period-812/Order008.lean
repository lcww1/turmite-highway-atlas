import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder008 135 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400500000100200300400500000100200000000000100000000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 3356
#last_grid gridOrder008 runOrder008

namespace Order008
def rule := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 76, 77, 80, 86, 92, 93, 103, 114, 125]
def split : Second.Split 9 := ⟨6,7,1,0,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400500000100200300400500000100200000000000100000000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 135 schedule :=
  Lift.checked (k:=134) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 76, 77, 80, 86, 92, 93, 103, 114, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=134) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 76, 77, 80, 86, 92, 93, 103, 114, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 135 schedule 3356 (start 15) gridOrder008 := runOrder008

theorem grid : Lift.gate 135 20 15 frame split 31226
    (Carrier.stop 135 schedule gridOrder008) = true := by decide +kernel

theorem entered : Lift.Entry rule 31226 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,32,37⟩ 134 15 31226
    (Carrier.stop 135 schedule gridOrder008) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31226 ≤ 134 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31226 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 76, 77, 80, 86, 92, 93]

theorem transferred : RawEntry witness split 31226 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31226 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31226 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=31226) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31226+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=31226) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 134 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31226 frame ∧
      Highway (fun i => orbit v (31226+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=134) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order008
