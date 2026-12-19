import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x295 261 0xd00e00000000100200000100200300000100200300400500600000100200000100000100000100000000000000000000100000100000100200300000000000000000100000000100000000100000100200000000000100200000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 15725
#last_grid gridRef14x295 runRef14x295

namespace Ref14x295
def rule := Lift.literal 260 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 211, 212, 214, 215, 217, 218, 219, 220, 221, 225, 227, 229, 230, 231, 232, 233, 234, 236, 238, 240, 243, 250, 254, 257, 258]
def split : Second.Split 12 := ⟨2,0,9,7,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00000000100200000100200300000100200300400500600000100200000100000100000100000000000000000000100000100000100200300000000000000000100000000100000000100000100200000000000100200000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 261 schedule :=
  Lift.checked (k:=260) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 211, 212, 214, 215, 217, 218, 219, 220, 221, 225, 227, 229, 230, 231, 232, 233, 234, 236, 238, 240, 243, 250, 254, 257, 258]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=260) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 211, 212, 214, 215, 217, 218, 219, 220, 221, 225, 227, 229, 230, 231, 232, 233, 234, 236, 238, 240, 243, 250, 254, 257, 258]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 261 schedule 15725 (start 25) gridRef14x295 := runRef14x295

theorem grid : Lift.gate 261 25 25 frame split 135898
    (Carrier.stop 261 schedule gridRef14x295) = true := by decide +kernel

theorem entered : Lift.Entry rule 135898 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-28,55,55⟩ 260 25 135898
    (Carrier.stop 261 schedule gridRef14x295) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 135898 ≤ 260 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 135898 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 258 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 211, 212, 214, 215, 217, 218, 219, 220, 221, 225, 227, 229, 230, 231, 232, 233, 234, 236, 238, 240, 243, 250, 254, 257, 258]

theorem transferred : RawEntry witness split 135898 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 135898 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 135898 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=135898) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (135898+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=135898) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 260 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 135898 frame ∧
      Highway (fun i => orbit v (135898+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=260) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x295
