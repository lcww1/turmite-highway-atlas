import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨914,1464,10,10⟩,0xfb3fcfe3feffbffff9f878060,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 10056113856
def period : Nat := 280

def a0 : Packed := ⟨(914,1468),.north,0x30300000000000000000307050507000000030300050b0b0500000003080602060c08060000030a0c05020a0000000003080b0d0d000000000000030a000000000000000003080000000000⟩
def a64 : Packed := ⟨(918,1466),.south,0x30300000000000000000308060608000000030301090f0d0600000003080a090e1109070000030a0f0b080e0100000003080b0e0e000000000000030a000000000000000003080000000000⟩
def a128 : Packed := ⟨(918,1472),.north,0x303000000000000000003070400000000000303010408060608000003070401090f0d0600000104080a090e1109070001040a0f0d0a0e0100000307090c1110000000000303050c000000000000000004090000000000⟩
def a192 : Packed := ⟨(920,1468),.north,0x304040300000000000004080804000000000304020409070608000207090401090f0d060002070a0a0a090e11090700030a0f100d0a0e01000003080b0d1110000000000303050c000000000000000004090000000000⟩
def a256 : Packed := ⟨(918,1472),.north,0x30300000000000000000307050403000000030300050a090400000003080602050a07060800030a0c05020a0f0d060003080b0d0d0a0e11090700030a11130e0a0e01000003080c0e1110000000000303050c000000000000000004090000000000⟩
def a280 : Packed := ⟨(916,1470),.north,0x30300000303000000000307050507030000030300050b0b0500000003080602060c08060800030a0c05020a100e060003080b0d0d0a0e11090700030a11130e0a0e01000003080c0e1110000000000303050c000000000000000004090000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRR.blank_if_entry
