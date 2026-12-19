import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x272 236 0x1000000000000000000000000000100000100200000000000000000100000100000100200000100200300400000100200000000100000000100000000000100000000000000100000100000000000100000000000100200300000000000000100000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 7305
#last_grid gridRef17x272 runRef17x272

namespace Ref17x272
def rule := Lift.literal 235 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 173, 174, 175, 176, 180, 181, 182, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197, 199, 200, 202, 203, 206, 211, 214, 216, 218, 219, 220, 221, 222, 225, 227, 228, 229, 230, 231, 232, 233, 234]
def split : Second.Split 15 := ⟨1,3,0,11,10,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0x1000000000000000000000000000100000100200000000000000000100000100000100200000100200300400000100200000000100000000100000000000100000000000000100000100000000000100000000000100200300000000000000100000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 173, 174, 175, 176, 180, 181, 182, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197, 199, 200, 202, 203, 206, 211, 214, 216, 218, 219, 220, 221, 222, 225, 227, 228, 229, 230, 231, 232, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=235) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 173, 174, 175, 176, 180, 181, 182, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197, 199, 200, 202, 203, 206, 211, 214, 216, 218, 219, 220, 221, 222, 225, 227, 228, 229, 230, 231, 232, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 7305 (start 24) gridRef17x272 := runRef17x272

theorem grid : Lift.gate 236 21 24 frame split 54047
    (Carrier.stop 236 schedule gridRef17x272) = true := by decide +kernel

theorem entered : Lift.Entry rule 54047 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-16,38,33⟩ 235 24 54047
    (Carrier.stop 236 schedule gridRef17x272) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54047 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54047 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 173, 174, 175, 176, 180, 181, 182, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197, 199, 200, 202, 203, 206, 211, 214, 216, 218, 219, 220, 221, 222, 225, 227, 228, 229, 230, 231, 232, 233, 234]

theorem transferred : RawEntry witness split 54047 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54047 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54047 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54047) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54047+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54047) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54047 frame ∧
      Highway (fun i => orbit v (54047+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x272
