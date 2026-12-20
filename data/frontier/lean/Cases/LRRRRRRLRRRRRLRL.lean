import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRRRRLRRRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨42,325,9,8⟩,0xfe7ffffffff7e1f060,⟨[.left,.right,.right,.right,.right,.right,.right,.left,.right,.right,.right,.right,.right,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 182923753
def period : Nat := 280

def a0 : Packed := ⟨(45,326),.east,0x1010101010100000001030404020208000001060a08050500000001060d0e000000000000080f00000000000000070000000000⟩
def a64 : Packed := ⟨(45,330),.west,0x1010101000000000001030505010101000001060b09050202080001060d0e09050500000103080f0f000000000101080f01000000000000070000000000⟩
def a128 : Packed := ⟨(45,328),.west,0x1010101010707010001030505050a0d060001060b0a0804070d0001060d0f09050500000103080f0f000000000101080f01000000000000070000000000⟩
def a192 : Packed := ⟨(47,326),.west,0x10303010107070100050a0805050a0d0600050d0e0b0904070d00060c0f100a050500000609090f0f000000000103090f01000000000000070000000000⟩
def a256 : Packed := ⟨(43,328),.west,0x1010101010100000001030404020208070101060a0805050b0e0601060d0e0b0906090d00080f10100a07060000071010100f000000000108101001000000000001080000000000⟩
def a280 : Packed := ⟨(47,328),.east,0x1010101010100000001030404020208070101060a0805050b0e0601060d0e0d0b070a0d00080f10140e080700000710111311000000000108111101000000000001080000000000⟩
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
end TurmiteLean.Highways.Frontier.LRRRRRRLRRRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LRRRRRRLRRRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRRRRLRRRRRLRL.blank_if_entry
