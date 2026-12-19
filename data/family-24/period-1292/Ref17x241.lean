import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x241 244 0x1001101200000000100200300000000000000000000000100000000000100200300400000000000000000000100200000000100200000000100200000000000100000100000000000000000100200000100000100200300400500600700000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 12449
#last_grid gridRef17x241 runRef17x241

namespace Ref17x241
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 194, 195, 196, 197, 198, 200, 202, 203, 204, 207, 208, 211, 212, 215, 216, 217, 218, 219, 220, 225, 226, 227, 229, 230, 231, 232, 233, 234, 235, 239, 240]
def split : Second.Split 15 := ⟨11,12,14,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0x1001101200000000100200300000000000000000000000100000000000100200300400000000000000000000100200000000100200000000100200000000000100000100000000000000000100200000100000100200300400500600700000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 194, 195, 196, 197, 198, 200, 202, 203, 204, 207, 208, 211, 212, 215, 216, 217, 218, 219, 220, 225, 226, 227, 229, 230, 231, 232, 233, 234, 235, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 194, 195, 196, 197, 198, 200, 202, 203, 204, 207, 208, 211, 212, 215, 216, 217, 218, 219, 220, 225, 226, 227, 229, 230, 231, 232, 233, 234, 235, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 12449 (start 21) gridRef17x241 := runRef17x241

theorem grid : Lift.gate 244 25 21 frame split 96680
    (Carrier.stop 244 schedule gridRef17x241) = true := by decide +kernel

theorem entered : Lift.Entry rule 96680 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,41,43⟩ 243 21 96680
    (Carrier.stop 244 schedule gridRef17x241) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96680 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96680 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 194, 195, 196, 197, 198, 200, 202, 203, 204, 207, 208, 211, 212, 215, 216, 217, 218, 219, 220, 225, 226, 227, 229, 230, 231, 232, 233, 234, 235, 239, 240]

theorem transferred : RawEntry witness split 96680 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96680 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96680 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96680) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96680+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96680) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96680 frame ∧
      Highway (fun i => orbit v (96680+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x241
