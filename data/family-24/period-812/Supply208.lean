import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSupply208 139 0xa00b00c00d00e00000100000000100200300400000100200000000000000000100200300400000100000100000000100000100200000100200300400500600700800900a00000100000100000000100200300000000100000100200300400500000100000000000100200300400000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 3245
#last_grid gridSupply208 runSupply208

namespace Supply208
def rule := Lift.literal 138 [9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 103, 106, 108, 109, 111, 113, 118, 119, 120, 121, 122, 125, 130, 131, 133]
def split : Second.Split 9 := ⟨2,4,8,4,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00b00c00d00e00000100000000100200300400000100200000000000000000100200300400000100000100000000100000100200000100200300400500600700800900a00000100000100000000100200300000000100000100200300400500000100000000000100200300400000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 103, 106, 108, 109, 111, 113, 118, 119, 120, 121, 122, 125, 130, 131, 133]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=138) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 103, 106, 108, 109, 111, 113, 118, 119, 120, 121, 122, 125, 130, 131, 133]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 3245 (start 23) gridSupply208 := runSupply208

theorem grid : Lift.gate 139 28 23 frame split 30336
    (Carrier.stop 139 schedule gridSupply208) = true := by decide +kernel

theorem entered : Lift.Entry rule 30336 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,39,33⟩ 138 23 30336
    (Carrier.stop 139 schedule gridSupply208) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30336 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30336 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 103, 106, 108, 109, 111, 113, 118, 119, 120, 121, 122, 125, 130, 131, 133, 141, 142, 145, 146, 147, 152, 153, 154, 155, 156, 158, 160, 161, 165, 166, 167, 168, 169, 170, 173, 175, 176, 180, 181, 182, 183, 185, 186, 189, 191, 192, 194, 195, 196]

theorem transferred : RawEntry witness split 30336 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30336 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30336 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=30336) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30336+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=30336) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30336 frame ∧
      Highway (fun i => orbit v (30336+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Supply208
