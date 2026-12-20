import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLLLLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-110,-266,10,9⟩,0x601f07e1fdfffffff7fcff,⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 140219932
def period : Nat := 364

def a0 : Packed := ⟨(-104,-258),.south,0xa0f00000000000000000a060c020100000000000a0801070100000000000505010802000000090e00000e0602000001040609090604000000000002020202000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-108,-262),.north,0xb1000000000000000000b070c020100000000000b09040a0201000000000507060e06010000090e0001140d05010001040609090a09020100000002020202010100000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-108,-260),.south,0xb1000000000000000000b080d030200000000000b0a060b0201000000000508080f06010000090e0204160f0601000104090e0e0e0a020100000106060606020100000001010101010100000000000000000000000000⟩
def a192 : Packed := ⟨(-108,-264),.north,0xb1000000000000000000b080e050300000000000b0b070d040100000000060a090f060100000a100406191107020002060b0f0f100f070200010206060607060501000001010101020201010000000000000000000000⟩
def a256 : Packed := ⟨(-108,-262),.south,0xb1000000000000000000b080e050300000000000b0b070d040100000000060a0910070201000a10040619120b060102060b0f0f10140f060101020606060a0e0a02010001010102060602010000000000010101010000⟩
def a320 : Packed := ⟨(-104,-264),.north,0xb1000000000000000000b080e050300000000000b0b070d040100000000060a0912090201000a10040619150f070102060b0f131415110802010206060b10100e06020001010203080906040000000000010102020000⟩
def a364 : Packed := ⟨(-106,-260),.south,0xb1000000000000000000b0a11060300000000000b0d0a0f050100000000060a0a160c0201000a1004061a1811070102060b0f141515110802010206090e10100e06020001010406090906040000000000020202020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a364 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a364 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a364 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLLLLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLLLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLLLRLLRRL.blank_if_entry
