import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x941 244 0x1001101200000100000100200000000000100000100000100000000100200000100200300000100200000100200000000000000100200000000100200000100200000100000000000100000000100000000000100200300400000100000000100000000100000000000100000000100200300000000000100000000000000000100000100000000000100200300400000000000100000000100200300400500000100200300400000000100000000000000000100200000100200300000000100200300000000100000000100000100200000000100000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 16749
#last_grid gridRef17x941 runRef17x941

namespace Ref17x941
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 99, 100, 101, 103, 104, 107, 109, 110, 112, 113, 117, 118, 122, 125, 126, 127, 128, 129, 131, 132, 137, 143, 144, 146, 147, 148, 153, 154, 155, 157, 159, 160, 161, 162, 163, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 189, 190, 191, 193, 194, 196, 197, 198, 200, 203, 206, 207, 210, 211, 212, 213, 216, 219, 223, 226, 227, 229, 231, 233, 234, 235, 238, 240]
def split : Second.Split 15 := ⟨8,11,2,4,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x1001101200000100000100200000000000100000100000100000000100200000100200300000100200000100200000000000000100200000000100200000100200000100000000000100000000100000000000100200300400000100000000100000000100000000000100000000100200300000000000100000000000000000100000100000000000100200300400000000000100000000100200300400500000100200300400000000100000000000000000100200000100200300000000100200300000000100000000100000100200000000100000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 103, 104, 107, 109, 110, 112, 113, 117, 118, 122, 125, 126, 127, 128, 129, 131, 132, 137, 143, 144, 146, 147, 148, 153, 154, 155, 157, 159, 160, 161, 162, 163, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 189, 190, 191, 193, 194, 196, 197, 198, 200, 203, 206, 207, 210, 211, 212, 213, 216, 219, 223, 226, 227, 229, 231, 233, 234, 235, 238, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 103, 104, 107, 109, 110, 112, 113, 117, 118, 122, 125, 126, 127, 128, 129, 131, 132, 137, 143, 144, 146, 147, 148, 153, 154, 155, 157, 159, 160, 161, 162, 163, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 189, 190, 191, 193, 194, 196, 197, 198, 200, 203, 206, 207, 210, 211, 212, 213, 216, 219, 223, 226, 227, 229, 231, 233, 234, 235, 238, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 16749 (start 17) gridRef17x941 := runRef17x941

theorem grid : Lift.gate 244 26 17 frame split 120815
    (Carrier.stop 244 schedule gridRef17x941) = true := by decide +kernel

theorem entered : Lift.Entry rule 120815 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-25,53,46⟩ 243 17 120815
    (Carrier.stop 244 schedule gridRef17x941) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 120815 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 120815 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 103, 104, 107, 109, 110, 112, 113, 117, 118, 122, 125, 126, 127, 128, 129, 131, 132, 137, 143, 144, 146, 147, 148, 153, 154, 155, 157, 159, 160, 161, 162, 163, 165, 166, 167, 171, 172, 174, 175, 176, 178, 179, 181, 182, 184, 189, 190, 191, 193, 194, 196, 197, 198, 200, 203, 206, 207, 210, 211, 212, 213, 216, 219, 223, 226, 227, 229, 231, 233, 234, 235, 238, 240]

theorem transferred : RawEntry witness split 120815 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 120815 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 120815 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=120815) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (120815+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=120815) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 120815 frame ∧
      Highway (fun i => orbit v (120815+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x941
