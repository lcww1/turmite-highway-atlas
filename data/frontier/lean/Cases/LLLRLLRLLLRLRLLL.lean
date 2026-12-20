import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨294,-250,8,9⟩,0xfcffffffffff7ffece,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right,.left,.right,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 105225277
def period : Nat := 288

def a0 : Packed := ⟨(295,-250),.east,0x303010100000000030704040500000001040707090000000104070a0b0000000306070b0f0000000409090c00000000000d0d0d00⟩
def a64 : Packed := ⟨(295,-244),.west,0x303030300000000030706040100000001040704040500000104060707090000030606070a0b0000030606080c0f000000050b0c0e00000000000f0f0e00⟩
def a128 : Packed := ⟨(299,-246),.west,0x3030304040300000307060709040000010407070907000202040708080a0002050607080a0b0003070707090c0f000303060c0c0e00000000000f0f0e00⟩
def a192 : Packed := ⟨(295,-246),.west,0x303010100000000030704040504030001040707080904000104070807090700030607080a090a00040707080a0c0b00040909080a0d0f000304070d0d0e00000000000f0f0e00⟩
def a256 : Packed := ⟨(299,-248),.east,0x303010100000000030704040504030001040707090a04000104070a0b0c08000306070b0f0e0c000407070b0f100d0004090b0c0f1010000304090f0f1000000000000f0f0e00⟩
def a288 : Packed := ⟨(297,-248),.east,0x303010100000000030704040504030001040707090a04000104070a0b0c08000306070b0f0e0c000409090c10100d00060d0d0d101010030806090f0f1000030300000f0f0e00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a288 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a288 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a288 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRLLL.blank_if_entry
