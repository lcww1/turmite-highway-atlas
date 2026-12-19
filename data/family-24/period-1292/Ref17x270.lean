import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x270 241 0x1000000000100200000100200000000100000100200300000100000100200300400000000000000000100000000000100000100000100000100000000000000000000000000000000000100200300000000100200000000100000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 13 "" 16384 5932
#last_grid gridRef17x270 runRef17x270

namespace Ref17x270
def rule := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 206, 208, 210, 211, 212, 214, 215, 216, 217, 218, 223, 225, 229, 231, 232, 235, 238, 239]
def split : Second.Split 15 := ⟨11,11,1,1,2,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0x1000000000100200000100200000000100000100200300000100000100200300400000000000000000100000000000100000100000100000100000000000000000000000000000000000100200300000000100200000000100000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 206, 208, 210, 211, 212, 214, 215, 216, 217, 218, 223, 225, 229, 231, 232, 235, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=240) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 206, 208, 210, 211, 212, 214, 215, 216, 217, 218, 223, 225, 229, 231, 232, 235, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 5932 (start 13) gridRef17x270 := runRef17x270

theorem grid : Lift.gate 241 19 13 frame split 56258
    (Carrier.stop 241 schedule gridRef17x270) = true := by decide +kernel

theorem entered : Lift.Entry rule 56258 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-16,34,34⟩ 240 13 56258
    (Carrier.stop 241 schedule gridRef17x270) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56258 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56258 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 183, 184, 187, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 206, 208, 210, 211, 212, 214, 215, 216, 217, 218, 223, 225, 229, 231, 232, 235, 238, 239]

theorem transferred : RawEntry witness split 56258 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56258 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56258 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=56258) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56258+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=56258) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56258 frame ∧
      Highway (fun i => orbit v (56258+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x270
