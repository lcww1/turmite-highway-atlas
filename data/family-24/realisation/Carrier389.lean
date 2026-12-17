import TurmiteLean.CarrierJoin
import Parts.C389P0
import Parts.C389P1
import Parts.C389P2
import Parts.C389P3

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#last_grid end389 p389part3
#join_carrier joined389 p389part 4

namespace Carrier389
def rs : List Nat := [63, 128, 193, 258, 323, 388]
def rule := Lift.literal 388 rs
def schedule := 0x100200300400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04000000100200300400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04000000100200300400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04000000100200300400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04000000100200300400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04000000100200300400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f
def split : Second.Split 63 := ⟨55,3,61,5,58,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-54,150),.west⟩

theorem valid : Carrier.Law rule 389 schedule :=
  Lift.checked (k:=388) (rs:=rs) (by decide +kernel)
theorem prefix_agrees : Lift.Compatible 63 rule :=
  Lift.compatible (k:=388) (rs:=rs) (by decide +kernel)

theorem blank_chain : Carrier.Chain 389 schedule 1679496 (start 176) end389 := joined389

theorem checked_grid : Lift.gate 389 23 176 frame split 111296800
    (Carrier.stop 389 schedule end389) = true := by decide +kernel

theorem entered : Lift.Entry rule 111296800 frame split :=
  Lift.gate_entry valid blank_chain checked_grid

theorem traversal : Lift.actions rule 111296800 (Lift.period 63) = turns split :=
  Lift.order (m:=63) (d:=split) (F:=frame) (w:=rule) (T:=111296800) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (111296800+i)) 5132 (-2,2) :=
  Lift.carried (m:=63) (d:=split) (F:=frame) (w:=rule) (T:=111296800) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Carrier389
