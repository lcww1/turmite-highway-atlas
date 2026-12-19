import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x375 229 0xc00d00e00000000000000000000000100000000000000000100200300400000000000000000000100000000100000100200000100000100200000100200000000100200000100200000100000000100200300400000100200300000100000000000000000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 27 "" 16384 13482
#last_grid gridRef13x375 runRef13x375

namespace Ref13x375
def rule := Lift.literal 228 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 195, 198, 200, 201, 203, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 219, 220, 221, 222, 223, 224, 225]
def split : Second.Split 11 := ⟨3,1,3,5,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-25),.east⟩
def schedule := 0xc00d00e00000000000000000000000100000000000000000100200300400000000000000000000100000000100000100200000100000100200000100200000000100200000100200000100000000100200300400000100200300000100000000000000000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 195, 198, 200, 201, 203, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 219, 220, 221, 222, 223, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=228) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 195, 198, 200, 201, 203, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 219, 220, 221, 222, 223, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 13482 (start 27) gridRef13x375 := runRef13x375

theorem grid : Lift.gate 229 15 27 frame split 96242
    (Carrier.stop 229 schedule gridRef13x375) = true := by decide +kernel

theorem entered : Lift.Entry rule 96242 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-28,46,47⟩ 228 27 96242
    (Carrier.stop 229 schedule gridRef13x375) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96242 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96242 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 177, 178, 180, 183, 186, 187, 190, 193, 195, 198, 200, 201, 203, 204, 205, 206, 207, 208, 213, 214, 215, 216, 217, 219, 220, 221, 222, 223, 224, 225]

theorem transferred : RawEntry witness split 96242 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96242 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96242 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=96242) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96242+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=96242) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96242 frame ∧
      Highway (fun i => orbit v (96242+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x375
