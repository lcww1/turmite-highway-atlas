import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRRLRRRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-924,-1347,11,9⟩,0x601ec3fbffbff7feffdff8ff,⟨[.left,.left,.right,.right,.right,.right,.right,.left,.right,.right,.right,.left,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 20946735208
def period : Nat := 312

def a0 : Packed := ⟨(-914,-1342),.south,0xf090000000000000000020e0e0900000000000000040e0d0c060200000a0c0e010e0b0b0a0500000008080c0c09090a0500000004060808060404020000000002030302000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-920,-1342),.north,0x100a0000000000000000030f0f0a00000000000000050f0d0d070200000b0d0f02110e0c0b05000000090a0f110e0b0a0500000004080a0b090404020000000104040404010000000000010101010101000000000000000000000000000000⟩
def a128 : Packed := ⟨(-922,-1344),.north,0x100a0000000000000000030f0f0a00010100000000050f0d0d080401000b0d0f02120f0d0d07010000090a0f13120d0c0801000004080b0d0f0a06050200000104050507050102020000010101010101000000000000000000000000000000⟩
def a192 : Packed := ⟨(-920,-1344),.north,0x100a0000000000000000030f0f0a00010100000000050f0d0d080401000b0d0f02120f0d0d07010000090a0f13120d0c0802010004080b0d100c0908040100010405070c0c0705040100010101040606040101010000000001010101000000⟩
def a256 : Packed := ⟨(-922,-1346),.south,0x100a0000000000000000030f0f0a00010100000000050f0d0d080401000b0d0f02120f0d0d08020000090a0f13120d0d09030200060a0b0d100d0b09050200040908080c0c0909070200020404060808060303020000000002030302000000⟩
def a312 : Packed := ⟨(-916,-1344),.south,0x100a00000000000000000410100b000101000000000612100f090401000b0d0f0214120e0e09020000090b1014140e0d0c060200060a0c0e110e0b0b0a0500040908080c0c09090a0500020404060808060404020000000002030302000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a312 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a312 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a312 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRRLRRRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRRLRRRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRRLRRRLLLLR.blank_if_entry
