import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1703,-853,9,8⟩,0x7fbfdffff3f9fcfe33,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left,.left,.left,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 35364277170
def period : Nat := 154

def a0 : Packed := ⟨(-1695,-849),.north,0x1010101010000000005040405020100000607090b0a0702010000000e0f0d090501000000000e0f0d0501000000000f040f050100000000050100000100⟩
def a64 : Packed := ⟨(-1697,-847),.north,0x102020303010100000606080b090601000708090e0f0d07020000000e0f0e0b0702000000000e0f0e0601000000000f040f050100000000050100000100⟩
def a128 : Packed := ⟨(-1701,-851),.south,0x101010101010000000205040405020100000607090b0a0702010708090e0f0d09050100000e0f0e0d0b05010000000e0f110c05010000000f0410090501000000050100000201⟩
def a154 : Packed := ⟨(-1696,-848),.north,0x101010101010000000205040405020100000607090b0a07020107090a0e0f0d09050100000f100e0f0d0501000002100f140f0501000002110511090501000000060200000201⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a154 26 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a154 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a154 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLRRLLLLR.blank_if_entry
