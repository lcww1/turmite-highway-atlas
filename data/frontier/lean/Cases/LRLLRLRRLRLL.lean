import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLRRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨442,-704,11,10⟩,0x18033ce79ff3ff7feffdffffffff,⟨[.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 1000310483
def period : Nat := 232

def a0 : Packed := ⟨(444,-697),.east,0x100000106090900000000010000060a0a0a0000000000000507080b01000000000000040608000a060000000000020609080605000000000001030402020400000000000001010101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(450,-703),.east,0x1000002070a0a00000000010000070c0b0b0000000000000508090b0100000000000106080a020b06000000000105090b0c0905000000000105060505050500000000020302020202020100000001000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(450,-697),.west,0x1010000000000000000000203000002070a0a00000002020000070c0b0b0000000102010609090b0100000000030508090a020b06000000040606090b0c0905000000040606060505050500000002060603020202020100000103030100000000000000000101000000000000⟩
def a192 : Packed := ⟨(442,-703),.west,0x1010000000000000000000203000002070a0a00000002030000070c0b0b0000010303010609090b010000010204060a0a0a020b060000000507080b0c0d09050000000406080b0906050500000002060807060404040100000103030101030303010000000101000001010101⟩
def a232 : Packed := ⟨(446,-699),.east,0x1010000000000000000000203000002070a0a00000002030000070c0d0d0000010303010609090e040000010204060a0a0a040d070000000507080b0d0e0b070000000406080c0a06060600000002060908060505050200000103040202040404020000000101010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLRRLRLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLL.blank_if_entry
