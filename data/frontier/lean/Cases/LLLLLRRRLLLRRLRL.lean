import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-451,762,10,10⟩,0x7fdff7fdff7ffffffcff3f81e,⟨[.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 2665327894
def period : Nat := 404

def a0 : Packed := ⟨(-445,763),.north,0x101050500000000000008090b06020505000000000e0804080c05000002050e080c010802000004000d0e020108020000000000060f0c0b050000000004060f070605000000000000000802000000⟩
def a64 : Packed := ⟨(-445,767),.south,0x4040101000000000003080b070100000000000a0f100803050500000001110a05090c05000003070f080c010802000005010e0f020108020000000001070f0c0b050000000005070f070605000000000000000802000000⟩
def a128 : Packed := ⟨(-447,769),.south,0x5050202000000000003090d080201010100000a12140c06060701000001140f0a0c0d07010003070f090f040903010005010e0f040308020000000001070f0c0b050000000005070f070605000000000000000802000000⟩
def a192 : Packed := ⟨(-445,769),.north,0x5050505000000000003090d0b0602050500000a12150d06070c05000001140f0b0d0d0b050003070f090f050c09050005010e0f04030b050000000001070f0c0b050000000005070f070605000000000000000802000000⟩
def a256 : Packed := ⟨(-449,763),.south,0x101010101010000000001070808070201010100030a100d0704070701000a12150d06090f07010001140f0b0d0f0e070103070f090f050d0b070105010e0f04030b060201000001070f0c0b060100000005070f070605000000000000000802000000⟩
def a320 : Packed := ⟨(-451,769),.south,0x1010101050500000000010708090b0602030300030a100e0804080902000a12150e080c110701000114100d0e1211070103070f0a10050e0c070105010e0f04040c06020100000107100d0b0601000000050710080707010000000000000903010100⟩
def a384 : Packed := ⟨(-447,765),.north,0x1010101050500000000010708090b0602050500030a100e0804080c05000a12150e080c110802000114100d0e1211080203070f0a10050e0c0b0505010e0f04040c06060500000107100e0c07020000000507100a0b0d050000000000000b06060500⟩
def a404 : Packed := ⟨(-447,765),.north,0x1010101050500000000010708090b0602050500030a100e0804080c05000a12150e080c110802000114100d0e1211080203070f0a10060f0c0b0505010e0f04060f0706050000010711110f08020000000507110c0c0d050000000000000b06060500⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a404 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a404 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a404 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRRLLLRRLRL.blank_if_entry
