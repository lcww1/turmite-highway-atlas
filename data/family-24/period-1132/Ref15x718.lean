import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x718 243 0xe00000100000000000100200300000100200000100200000000000000000000100200000100200300000100200300400000100200000100000100000000100000100000100200000100000000100000100200300400500600000000000100200300400000100000000000000100000000000000000100200300400500000000100000000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 14509
#last_grid gridRef15x718 runRef15x718

namespace Ref15x718
def rule := Lift.literal 242 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 190, 192, 193, 195, 198, 200, 202, 203, 205, 207, 210, 215, 219, 222, 223, 224, 225, 226, 227, 230, 233, 237, 238, 239, 241]
def split : Second.Split 13 := ⟨4,3,4,6,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xe00000100000000000100200300000100200000100200000000000000000000100200000100200300000100200300400000100200000100000100000000100000100000100200000100000000100000100200300400500600000000000100200300400000100000000000000100000000000000000100200300400500000000100000000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 190, 192, 193, 195, 198, 200, 202, 203, 205, 207, 210, 215, 219, 222, 223, 224, 225, 226, 227, 230, 233, 237, 238, 239, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=242) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 190, 192, 193, 195, 198, 200, 202, 203, 205, 207, 210, 215, 219, 222, 223, 224, 225, 226, 227, 230, 233, 237, 238, 239, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 14509 (start 18) gridRef15x718 := runRef15x718

theorem grid : Lift.gate 243 15 18 frame split 92207
    (Carrier.stop 243 schedule gridRef15x718) = true := by decide +kernel

theorem entered : Lift.Entry rule 92207 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-22,44,40⟩ 242 18 92207
    (Carrier.stop 243 schedule gridRef15x718) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 92207 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 92207 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 190, 192, 193, 195, 198, 200, 202, 203, 205, 207, 210, 215, 219, 222, 223, 224, 225, 226, 227, 230, 233, 237, 238, 239, 241]

theorem transferred : RawEntry witness split 92207 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 92207 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 92207 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=92207) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (92207+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=92207) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 92207 frame ∧
      Highway (fun i => orbit v (92207+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x718
