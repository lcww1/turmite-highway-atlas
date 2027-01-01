import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRLRRLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1341,-1927,9,9⟩,0x381e3f9ffffffbfcfe3f,⟨[.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 62443084683
def period : Nat := 256

def a0 : Packed := ⟨(-1336,-1919),.west,0x70100000000000000090400000000000b0d0f0502000000000d050308030100000104070a0c06010000000002030606010000000000010101010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1336,-1923),.east,0x802010000000000000a0601000000000b0e110804000000000d080a0d0502000001040a111107020000000003050809030000000000010103030000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1338,-1919),.west,0x804020000000000000b0802000000000c0f120904000000000f0b0d0f0502000002060d151308030100010104070a0c060100000000020306060100000000000101010100000000000000000000⟩
def a192 : Packed := ⟨(-1338,-1923),.west,0x804030000000000000b0904010000000c0f120a06010000000f0b0e110804000002060d181a0c0502000101040a1110070200000000030508090300000000000101030300000000000000000000⟩
def a256 : Packed := ⟨(-1338,-1921),.west,0x804030000000000000b0a05010000000c0f120c07010000000f0c0f120904000002060f1b1d0f0502000102060d151308030100010104070a0c0601000000000203060601000000000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRLRRLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRRLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLRRLRLLRR.blank_if_entry
