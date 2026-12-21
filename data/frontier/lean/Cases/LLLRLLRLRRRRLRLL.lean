import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-590,-646,8,12⟩,0x303c7fffdf3f3f7f7f7fffdf,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.right,.right,.left,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 1025855790
def period : Nat := 276

def a0 : Packed := ⟨(-585,-635),.south,0x8020000000000000a0709030000000d0e0c06000000090e0d0b060000000309000b090300000000090c090300000000030608030000000c0600030300000006080300000000000003030000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-587,-645),.south,0x9030000000000000b0809030000000e110f070000000a100f0e08030300040a000b0a0703000000090c090401000000030608040100000c0600040703000006080401030300000003050200000000000001010000000000000000000000⟩
def a128 : Packed := ⟨(-587,-639),.south,0x9030000000000000b0809030000000e110f070000000a100f0e09040300040a000b0a0804000000090c0a0804000000030609090702000c0600040907020007090402040300000408080400000000030404030000000000000000000000⟩
def a192 : Packed := ⟨(-585,-645),.south,0x9030000000000000b0809030000000e110f070003030a100f0e09050703040a000b0b0a05000000090c0a090500000003070a0a0802000c0701050b080200070a05020507030004090a0500030300030405070300000000000003030000⟩
def a256 : Packed := ⟨(-587,-641),.north,0x9030000000000000b0809030000000e110f070003030a100f0e09060803040a000c0d0c06000000090e0c0a0600000003080b0a0903000d0803080c090300080d080306080300060c0c0600030303080606080300000303000003030000⟩
def a276 : Packed := ⟨(-587,-637),.south,0x9030000000000000b080a040000000e110f080204030a100f0f0a070903040a000d0e0c06000000090e0d0b0600000003090d0b0903000d0804090c090300080d080306080300060c0c0600030303080606080300000303000003030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a276 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a276 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a276 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRRRRLRLL.blank_if_entry
