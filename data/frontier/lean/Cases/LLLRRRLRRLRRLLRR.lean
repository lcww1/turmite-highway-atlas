import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRLRRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-195,-337,7,10⟩,0x1c3e7cfffff7ffff9f,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 159253424
def period : Nat := 300

def a0 : Packed := ⟨(-190,-328),.south,0xe090300000000030a0200000000030b0401000000040c0601000003010e0a0300000a0b0f0e05000000060a0b050000000303030300000000000000000000000000000000⟩
def a64 : Packed := ⟨(-190,-336),.south,0xf0a0300000000040c0301010000040f0a0501000005100c05010004030f0b0501000b0c0f0e06010000060a0b060100000404040501000000010101010000000000000000⟩
def a128 : Packed := ⟨(-190,-336),.south,0xf0a0300000000040c030101000004100b0501000006110d0601000505110d0601000c0f14110601000009100f070100020707070803000202010103030000000000000000⟩
def a192 : Packed := ⟨(-194,-336),.north,0xf0a0300000000040c030101000004100b0501000006110d0601000505110e0701000c101512090300000b13110b0703030809090b09030303010205060200000001010202⟩
def a256 : Packed := ⟨(-194,-332),.north,0xf0a0300000000040c030101000004100b0501000006120e070200050512100903010c1015130c0601000b13110e0a0303080a0b0f0e05030302060a0b0500000003030303⟩
def a300 : Packed := ⟨(-192,-330),.south,0xf0b0400000000050e050403000005120e090300000614130a0200050514130b04010c1016140c0601000b13110e0a0303080a0b0f0e05030302060a0b0500000003030303⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a300 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a300 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a300 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRLRRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLRRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLRRLLRR.blank_if_entry
