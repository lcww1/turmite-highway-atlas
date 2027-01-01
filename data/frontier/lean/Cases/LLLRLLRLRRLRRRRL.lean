import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1827,-2783,9,11⟩,0x783c1ffffffffffffbfdfeff,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.right,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 62081381937
def period : Nat := 284

def a0 : Packed := ⟨(1835,-2778),.west,0x5000000000000000005030300000000000009070300000e0e0a0205070300000e0f0c0400030300000a0e0b080300000000060a0c0a0300000000070506080300000000000000030300000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1829,-2776),.west,0x601030300000000000706070300000000000a0a0500000f100b0205090400000f120f0501040300000d120d0904000000000a0e0c0a0300000000080606080300000000000000030300000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(1831,-2782),.west,0x601030300000000000706070300000000000b0b0500000f100b03080b0500000f120f0703050703000d120d0a05000303000a0e0c0a0401000000080607090401000000000004080703000000000003040303000000000000000000000000⟩
def a192 : Packed := ⟨(1827,-2776),.west,0x601030300000000000706070300000000000b0b0500000f100b03080b0502010f12100904050805010d130e0d08010403000a100e0d0a040000000807090b0907020000000004080907020000000003040403000000000000000000000000⟩
def a256 : Packed := ⟨(1829,-2780),.west,0x601030300000000000706070300000000000b0b0500000f100b030a0d0503030f12100a07080907030d130e0e0a020507030a100e0f0c040003030807090d0b08020000000004080b09020000000003040507030000000000000003030000⟩
def a284 : Packed := ⟨(1833,-2780),.west,0x601030300000000000706070300000000000b0b0500000f100b030a0d0503030f12100a07080907030d130e0e0a020507030a100e0f0c0400030308080a0e0b080300000001060a0c0a030000000307050608030000000303000003030000⟩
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
end TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRLRRRRL.blank_if_entry
