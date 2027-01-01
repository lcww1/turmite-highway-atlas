import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3313,-20,10,11⟩,0x37fffdfffffff3fdff7fcdf3780e,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 65015591218
def period : Nat := 264

def a0 : Packed := ⟨(-3307,-19),.north,0x101010100000000040305070401000000000806080a05010000000000000a08050100000000000e0a08050101010000000e0a0804020301000000000a070004020100000000060400040201000000000000000004000000⟩
def a64 : Packed := ⟨(-3305,-11),.north,0x102010101000000000404070805020000000008070b0d07020000000000000e0d070200000000000f0f0d070201010000000f0f0d05020301000000000d0a0004020100000000070500040201000000000000000004000000⟩
def a128 : Packed := ⟨(-3309,-11),.north,0x10101010101000000000103020204020000000404070805040200000008070b0d07040200000000000e0d070402010100000f0f0d070405040100000f0f0d05030604010000000d0a0004020403000000070500040305030000000000000005020100⟩
def a192 : Packed := ⟨(-3311,-11),.south,0x101000000000101000001030403030402000000000408060607030000000507090a09070300000009080b0d09070300000000000e0d070503010100000f0f0d070405040100000f0f0d05030604010000000d0a0004020403000000070500040305030000000000000005020100⟩
def a256 : Packed := ⟨(-3309,-19),.south,0x10100000101010100000103040305070401000000040806080a050100000507090b0a080501000009080b0e0a080501010100000e0e0a0804020301000f0f0e0a0706040201000f0f0d06040604020100000d0a0005030504000000070500040406030000000000000005020100⟩
def a264 : Packed := ⟨(-3309,-17),.north,0x10100000101010100000103040305070401000000040806080a050100000507090b0a080501000009080b0e0a080501010100000e0e0a0804020301000f0f0e0a0706040201000f0f0d06040604020100000d0a0006050604000000070500050607030000000000000005020100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a264 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a264 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a264 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLRRLRR.blank_if_entry
