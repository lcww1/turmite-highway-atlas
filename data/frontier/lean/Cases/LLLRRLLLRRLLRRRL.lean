import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLRRLLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨661,-723,7,8⟩,0x6cffffefdfbf7c,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 3946777822
def period : Nat := 260

def a0 : Packed := ⟨(661,-717),.south,0xd0c0000000207050e070000020e08020c0000020c0f090000000203050500000000010101000000000000000000000000000000⟩
def a64 : Packed := ⟨(665,-719),.south,0xe0d0000000309071109000106120a040d000109131009000001080a070500000101030301000000000000000000000000000000⟩
def a128 : Packed := ⟨(665,-719),.south,0xe0d0000000309081209000308130d060d00030f19130a0000030e10090500000305060502000000020201010000000000000000⟩
def a192 : Packed := ⟨(665,-723),.south,0xe0d0000000309081209000309140d060d0106131b130a00010c1711090500020b0d080502000202040502010000000001010000⟩
def a256 : Packed := ⟨(665,-719),.south,0x101000f0e000001060e0b130a00030d1b10070e0207141d170d00020e18120c0700020c0f090502000203050502010000010101010000⟩
def a260 : Packed := ⟨(663,-719),.south,0x101000f0e000001060e0b130a00030d1c11070e0207151e170d00020e18120c0700020c0f090502000203050502010000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLRRLLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRLLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRLLRRRL.blank_if_entry
