import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨450,730,10,10⟩,0xfc3f8ff3fcffbffff3f07c070,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 2708338140
def period : Nat := 284

def a0 : Packed := ⟨(450,734),.north,0x10101010101000000000104030305030000000001030605080c070000000103060a0b0f000700000104080d0f0d0000000001040c0d0000000000000104090c0000000000000002050a00000000⟩
def a64 : Packed := ⟨(456,734),.north,0x202020201010000000002060404070400000000020508080a0d0800000002050a0d0b0f0108000002070a0d0f0d0000000002060e0e00000000000001070e0e0000000000000004080b00000000⟩
def a128 : Packed := ⟨(454,734),.north,0x10101010101000000000104030305030100000001030605080a04000000010306090a0c0d0800000106090b0d0b0f01080001060b0c0e0f0d0000000104080f0e00000000000102070e0e0000000000000004080b00000000⟩
def a192 : Packed := ⟨(454,734),.north,0x202020201010000000002060404070401000000020508080a0b0500000002050a0d0b0d0e08000002090b0c0f0d1001080002080c0d0f100e00000001050a100e00000000000103080e0e0000000000000004080b00000000⟩
def a256 : Packed := ⟨(456,738),.south,0x101010100000000000001040302020101000000010306050508050100000103060a0a0c0d0600000104080d0f0d0f0f080001040c0d0e120e1001080104090c0e10100e00000102050a100e00000000000103080e0e0000000000000004080b00000000⟩
def a284 : Packed := ⟨(452,736),.north,0x10101010101000000000104030305030100000001030605080c070200000103060a0b0f100700000104080d0f0d1010080001040c0d0e120e1001080104090c0e10100e00000102050a100e00000000000103080e0e0000000000000004080b00000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a284 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a284 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a284 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLLLRRR.blank_if_entry
