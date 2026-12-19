import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x852 196 0xe00f01000000100000000100000100200300000000100200300000100000100200000000100000100200300000100000000000000000100000100200300000000000000100000100000000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 4058
#last_grid gridRef15x852 runRef15x852

namespace Ref15x852
def rule := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 149, 151, 152, 153, 154, 158, 160, 161, 162, 163, 164, 166, 170, 172, 173, 176, 178, 182, 183, 187, 189, 190, 192]
def split : Second.Split 13 := ⟨5,11,1,5,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f01000000100000000100000100200300000000100200300000100000100200000000100000100200300000100000000000000000100000100200300000000000000100000100000000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 149, 151, 152, 153, 154, 158, 160, 161, 162, 163, 164, 166, 170, 172, 173, 176, 178, 182, 183, 187, 189, 190, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=195) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 149, 151, 152, 153, 154, 158, 160, 161, 162, 163, 164, 166, 170, 172, 173, 176, 178, 182, 183, 187, 189, 190, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 4058 (start 11) gridRef15x852 := runRef15x852

theorem grid : Lift.gate 196 20 11 frame split 42762
    (Carrier.stop 196 schedule gridRef15x852) = true := by decide +kernel

theorem entered : Lift.Entry rule 42762 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,43,36⟩ 195 11 42762
    (Carrier.stop 196 schedule gridRef15x852) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42762 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42762 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 192 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 149, 151, 152, 153, 154, 158, 160, 161, 162, 163, 164, 166, 170, 172, 173, 176, 178, 182, 183, 187, 189, 190, 192]

theorem transferred : RawEntry witness split 42762 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42762 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42762 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42762) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42762+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42762) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42762 frame ∧
      Highway (fun i => orbit v (42762+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x852
