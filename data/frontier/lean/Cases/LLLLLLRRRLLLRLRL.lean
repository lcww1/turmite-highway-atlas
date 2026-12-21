import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRRRLLLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-220,-687,9,9⟩,0xc070f87efeff7fffffc,⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 1880618716
def period : Nat := 420

def a0 : Packed := ⟨(-220,-682),.south,0x1090000000000000008060400000000010704020700000000060c0a0e0f0b0000050e04090a00000000050e0f01020900000005050505060600000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-214,-684),.south,0x109000000000000000907040000000001080604080000000007100d11130c0001060f080d0e0300000107101003040900000108080605060600000101010100000000000000000000000000⟩
def a128 : Packed := ⟨(-218,-682),.north,0x109000000000000000907040000000001080604080000000007100d12140c0001060f080e100400000108111408070b000001080a0b0a0a0d05000101020201010505000000000000000000⟩
def a192 : Packed := ⟨(-216,-684),.north,0x20a000000000000000a0a0600000000010907070b0000000008110e16170c00010710080e12060000010b141408070b0000050e0e0d0a0a0d05000505030301010505000000000000000000⟩
def a256 : Packed := ⟨(-216,-686),.south,0x20a000000000000000a0a0600000000010907070b0000000008110e16170c000107120b0f12060001020b16190b070b0001081112120c0a0d0501080b0a0601010505010103030000000000⟩
def a320 : Packed := ⟨(-212,-684),.north,0x20a000000000000000a0a0600000000010907070b0000000008110e16170c000107120b0f12060003040b16190b070b00040b1114140c0a0d05050d0d0e0e06010505050505050505000000⟩
def a384 : Packed := ⟨(-216,-684),.south,0x20a000000000000000a0a0600000000010907070b0000000008121017170c000107120d1315070005060b161b0f0b0d00050e131618100d0e05050e0f101109020505050505050606000000⟩
def a420 : Packed := ⟨(-218,-684),.south,0x20a000000000000000a0a0600000000010907070b0000000008161417170c00010714121716070005060c1a1e0f0b0d00050e14191a100d0e05050e0f111209020505050505050606000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a420 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a420 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a420 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRRRLLLRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRRLLLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRRLLLRLRL.blank_if_entry
