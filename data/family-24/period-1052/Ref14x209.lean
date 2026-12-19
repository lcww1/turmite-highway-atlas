import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x209 225 0xd00000000000100000100200300400000100000000100000100200000000000100000000100000000100000100000100200300400500000000000100000000100200300400500600700800900a00000000100000000000000100000000100200000100200000100200300400000000000100000000100000100200000100200000100000000100000100200300000100000100000000100200300000100000000000100000100000100200000100000100200000100200000100000100000000100200300400500600000100200000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 29 "" 16384 13876
#last_grid gridRef14x209 runRef14x209

namespace Ref14x209
def rule := Lift.literal 224 [12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 183, 184, 186, 187, 188, 194, 196, 198, 199, 201, 202, 204, 205, 206, 209, 211, 212, 214, 219, 221, 222, 223]
def split : Second.Split 12 := ⟨8,5,11,1,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,10),.west⟩
def schedule := 0xd00000000000100000100200300400000100000000100000100200000000000100000000100000000100000100000100200300400500000000000100000000100200300400500600700800900a00000000100000000000000100000000100200000100200000100200300400000000000100000000100000100200000100200000100000000100000100200300000100000100000000100200300000100000000000100000100000100200000100000100200000100200000100000100000000100200300400500600000100200000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 183, 184, 186, 187, 188, 194, 196, 198, 199, 201, 202, 204, 205, 206, 209, 211, 212, 214, 219, 221, 222, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=224) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 183, 184, 186, 187, 188, 194, 196, 198, 199, 201, 202, 204, 205, 206, 209, 211, 212, 214, 219, 221, 222, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 13876 (start 29) gridRef14x209 := runRef14x209

theorem grid : Lift.gate 225 23 29 frame split 109092
    (Carrier.stop 225 schedule gridRef14x209) = true := by decide +kernel

theorem entered : Lift.Entry rule 109092 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-32,50,54⟩ 224 29 109092
    (Carrier.stop 225 schedule gridRef14x209) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109092 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109092 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 183, 184, 186, 187, 188, 194, 196, 198, 199, 201, 202, 204, 205, 206, 209, 211, 212, 214, 219, 221, 222, 223]

theorem transferred : RawEntry witness split 109092 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109092 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109092 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=109092) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109092+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=109092) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109092 frame ∧
      Highway (fun i => orbit v (109092+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x209
