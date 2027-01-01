import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-987,1421,6,10⟩,0x3cf3dffdf7df1c3,⟨[.left,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 40008067780
def period : Nat := 206

def a0 : Packed := ⟨(-982,1426),.north,0x2010100000009070100000f03090200030c02080200000b000a0400000a030b0400000b02090200000000080200000000000100⟩
def a64 : Packed := ⟨(-986,1422),.north,0x2010100000009070100000f03090200040d040a0301000d050e0601000c09100702000c050e07020000000a0501000000000201⟩
def a128 : Packed := ⟨(-986,1428),.south,0x203030000000a0902000011050a0300040f080e0804000f0a130b04000e0b120902000c050f08020000000b0601000000000201⟩
def a192 : Packed := ⟨(-984,1428),.north,0x202010100000509070100000c1009020013090f080204110a100a04000f0a130b04000e0b120902000c050f08020000000b0601000000000201⟩
def a206 : Packed := ⟨(-983,1427),.north,0x202010100000509070100000f13090200130c12080204120b100a04000f0a130b04000e0b120902000c050f08020000000b0601000000000201⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a206 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a206 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a206 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRLLLRLLLL.blank_if_entry
