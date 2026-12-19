import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x161 224 0x1000000100200000000100200000100200300000000000000000100200000000000100200000000000000000000000000100200300000000100200000000100000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 12 "" 16384 3535
#last_grid gridRef17x161 runRef17x161

namespace Ref17x161
def rule := Lift.literal 223 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 211, 215, 218, 219, 222]
def split : Second.Split 15 := ⟨12,3,14,0,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1000000100200000000100200000100200300000000000000000100200000000000100200000000000000000000000000100200300000000100200000000100000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 211, 215, 218, 219, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 211, 215, 218, 219, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 3535 (start 12) gridRef17x161 := runRef17x161

theorem grid : Lift.gate 224 21 12 frame split 38580
    (Carrier.stop 224 schedule gridRef17x161) = true := by decide +kernel

theorem entered : Lift.Entry rule 38580 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,28,32⟩ 223 12 38580
    (Carrier.stop 224 schedule gridRef17x161) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38580 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38580 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 211, 215, 218, 219, 222]

theorem transferred : RawEntry witness split 38580 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38580 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38580 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=38580) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38580+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=38580) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38580 frame ∧
      Highway (fun i => orbit v (38580+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x161
