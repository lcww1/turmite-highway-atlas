import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x721 244 0x1000000000000000100000100200000100200000000100000000100200300400500600000100200300000000100200300000000100000100200300400000100000000100000100000100000100200000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 13917
#last_grid gridRef17x721 runRef17x721

namespace Ref17x721
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 208, 210, 211, 215, 216, 220, 227, 228, 230, 231, 234, 237, 239, 240, 241, 242]
def split : Second.Split 15 := ⟨3,3,1,9,10,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-10),.east⟩
def schedule := 0x1000000000000000100000100200000100200000000100000000100200300400500600000100200300000000100200300000000100000100200300400000100000000100000100000100000100200000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 208, 210, 211, 215, 216, 220, 227, 228, 230, 231, 234, 237, 239, 240, 241, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 208, 210, 211, 215, 216, 220, 227, 228, 230, 231, 234, 237, 239, 240, 241, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 13917 (start 25) gridRef17x721 := runRef17x721

theorem grid : Lift.gate 244 17 25 frame split 84976
    (Carrier.stop 244 schedule gridRef17x721) = true := by decide +kernel

theorem entered : Lift.Entry rule 84976 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,44,36⟩ 243 25 84976
    (Carrier.stop 244 schedule gridRef17x721) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84976 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84976 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 208, 210, 211, 215, 216, 220, 227, 228, 230, 231, 234, 237, 239, 240, 241, 242]

theorem transferred : RawEntry witness split 84976 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84976 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84976 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84976) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84976+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84976) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84976 frame ∧
      Highway (fun i => orbit v (84976+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x721
