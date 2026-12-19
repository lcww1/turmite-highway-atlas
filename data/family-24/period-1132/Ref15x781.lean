import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x781 244 0xe00000100000000000100200300400500600700000000100000000100200300000000100200300400000000000000000000100200300000100000000100200300000000100200000000100000000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 27 "" 16384 25366
#last_grid gridRef15x781 runRef15x781

namespace Ref15x781
def rule := Lift.literal 243 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 193, 195, 196, 199, 200, 204, 205, 207, 211, 212, 213, 214, 215, 216, 221, 222, 226, 227, 229, 230, 238, 239, 240, 242]
def split : Second.Split 13 := ⟨4,7,11,6,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,24),.west⟩
def schedule := 0xe00000100000000000100200300400500600700000000100000000100200300000000100200300400000000000000000000100200300000100000000100200300000000100200000000100000000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 193, 195, 196, 199, 200, 204, 205, 207, 211, 212, 213, 214, 215, 216, 221, 222, 226, 227, 229, 230, 238, 239, 240, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=243) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 193, 195, 196, 199, 200, 204, 205, 207, 211, 212, 213, 214, 215, 216, 221, 222, 226, 227, 229, 230, 238, 239, 240, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 25366 (start 27) gridRef15x781 := runRef15x781

theorem grid : Lift.gate 244 20 27 frame split 160984
    (Carrier.stop 244 schedule gridRef15x781) = true := by decide +kernel

theorem entered : Lift.Entry rule 160984 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-20,58,53⟩ 243 27 160984
    (Carrier.stop 244 schedule gridRef15x781) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 160984 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 160984 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 193, 195, 196, 199, 200, 204, 205, 207, 211, 212, 213, 214, 215, 216, 221, 222, 226, 227, 229, 230, 238, 239, 240, 242]

theorem transferred : RawEntry witness split 160984 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 160984 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 160984 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=160984) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (160984+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=160984) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 160984 frame ∧
      Highway (fun i => orbit v (160984+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x781
