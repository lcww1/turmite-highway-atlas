import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x082 243 0x1000000100200000100200000100000100200000000100200300400500000100200300400000000000100000000000000000000100200300400500000000000100200300000000100200300400500600000000100200000000000100000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 11259
#last_grid gridRef17x082 runRef17x082

namespace Ref17x082
def rule := Lift.literal 242 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 229, 230, 233, 235, 238, 241]
def split : Second.Split 15 := ⟨0,5,2,12,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0x1000000100200000100200000100000100200000000100200300400500000100200300400000000000100000000000000000000100200300400500000000000100200300000000100200300400500600000000100200000000000100000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 229, 230, 233, 235, 238, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=242) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 229, 230, 233, 235, 238, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 11259 (start 19) gridRef17x082 := runRef17x082

theorem grid : Lift.gate 243 24 19 frame split 102563
    (Carrier.stop 243 schedule gridRef17x082) = true := by decide +kernel

theorem entered : Lift.Entry rule 102563 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,41,52⟩ 242 19 102563
    (Carrier.stop 243 schedule gridRef17x082) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102563 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102563 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 183, 184, 185, 188, 189, 196, 197, 201, 202, 203, 209, 210, 211, 212, 213, 214, 216, 217, 218, 223, 229, 230, 233, 235, 238, 241]

theorem transferred : RawEntry witness split 102563 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102563 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102563 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=102563) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102563+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=102563) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102563 frame ∧
      Highway (fun i => orbit v (102563+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x082
