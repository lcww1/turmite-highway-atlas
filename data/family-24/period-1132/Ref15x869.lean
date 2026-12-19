import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x869 197 0xe00000000000000000000100200000000000000000000100000000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 8125
#last_grid gridRef15x869 runRef15x869

namespace Ref15x869
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 192, 193, 194, 195]
def split : Second.Split 13 := ⟨5,2,1,5,9,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-22),.east⟩
def schedule := 0xe00000000000000000000100200000000000000000000100000000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 192, 193, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 192, 193, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 8125 (start 16) gridRef15x869 := runRef15x869

theorem grid : Lift.gate 197 15 16 frame split 59392
    (Carrier.stop 197 schedule gridRef15x869) = true := by decide +kernel

theorem entered : Lift.Entry rule 59392 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-25,35,41⟩ 196 16 59392
    (Carrier.stop 197 schedule gridRef15x869) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59392 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59392 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 190, 191, 192, 193, 194, 195]

theorem transferred : RawEntry witness split 59392 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59392 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59392 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=59392) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59392+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=59392) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59392 frame ∧
      Highway (fun i => orbit v (59392+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x869
