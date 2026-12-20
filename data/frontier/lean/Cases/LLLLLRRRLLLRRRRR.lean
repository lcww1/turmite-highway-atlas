import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨429,-431,10,10⟩,0x301e0fffffffbfefffffffbfc,⟨[.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 659890044
def period : Nat := 344

def a0 : Packed := ⟨(430,-424),.south,0x100000000000000000004090000000000000001050b0f0d0d0508000001070d0805000801000001070602080f00000000010101060d0a080000000000010707040301000000000101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(434,-428),.north,0x100000000000000000004090000000000000001050b100e0f0809000001070e0b09050c020000010707050c130200000001010107100c080000000000030a0a060301000000000404020200000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(432,-428),.south,0x1000000000000000000050a0000000000000002060c110e0f0809000002080f0d0a050c020000050d0a070e14020000000506040a120e090000000000060d0b080401000000000505030300000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(432,-428),.south,0x102000000000000000001070b0000000000000003080e120e0f08090001040a100e0b050c020001070e0b091015020000010707050c14100a0000010101070e0d0a0501000000010707050400000000000101010100000000000000000000000000⟩
def a256 : Packed := ⟨(434,-426),.south,0x102000000000000000001070b00000000000000050a0e120e0f08090004080c110e0b050c0200040a0e0b091015020000050c08050c14100a0000050502080e0e0b0501000000050c08060500000000000505020200000000000000000000000000⟩
def a320 : Packed := ⟨(434,-426),.south,0x102000000000000000102070b00000000000001070b0e120e0f08090004090e120e0b050c0201050b0f0c0a1015020001070d08050d15110b0001070602080f100d0702010101060d0a080702010000010707040301010000000101010100000000⟩
def a344 : Packed := ⟨(432,-426),.south,0x102000000000000000102070b00000000000001070b0e120e0f08090004090e120e0e080c0201050b0f0d0d1518020001070d08051018110b0001070602080f100d0702010101060d0a080702010000010707040301010000000101010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a344 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a344 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a344 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRRRR.blank_if_entry
