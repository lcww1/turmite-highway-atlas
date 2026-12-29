import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLLLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-86,-759,13,9⟩,0xce067b7f7bffffffffffffffffffc,⟨[.left,.left,.left,.right,.left,.left,.left,.left,.left,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 734196905
def period : Nat := 376

def a0 : Packed := ⟨(-85,-752),.east,0xb09000000000000000300000b020a0b000003000000030403060b000a0b0b0a000000000004080a0a000107060b00000003070908080a0a07070a00000003040407070303070703000000000000030300000303000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-79,-756),.west,0xc0a000000000000000300000c030b0c000004000000030707070b000b0c0c0b000000000408080a0a000208060b00000004080908080a0a07070a00000307070507070303070703000003070501030300000303000000000303000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-79,-752),.east,0xc0a000000000000000300000c040b0c000004000000030909080c000b0c0c0b00000000060c0a0a0a000208060b000000040b0c08090b0a07070a000003070a0a0a0b0503070703000003070704060904000303000000000303000003030000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-75,-754),.east,0x3030000030f0a0000000000000407000010070b0c000004000004090c0b090c000b0c0c0b000003070b0e0a0a0a000208060b000002060b0c08090b0a07070a000003070a0a0a0b0503070703000003070704060904000303000000000303000003030000000000000000000000000000000000⟩
def a256 : Packed := ⟨(-81,-756),.west,0x3030000030f0a0000000000000407000010070b0c000004000004090c0b090c000b0c0c0b000307070b0e0a0a0a000208060b030403060b0c08090b0a07070a000004080a0a0b0b05030707030003070908080a0904000303000003040407070303030000000000000000030300000000000000⟩
def a320 : Packed := ⟨(-83,-756),.west,0x3030000030f0a0000000000000407000010070b0c000004000004090c0b090c000b0c0c0b000307070b0e0a0b0b000208060b030403060b0c0a0b0b0a07080b000004080a0a0c0d07050a0b050003070908080a0a07030609040003040407070303070400030300000000030300000303000000⟩
def a376 : Packed := ⟨(-83,-754),.east,0x3030000030f0a0000000000000407000010070b0c000307000004090c0b090c000b0d110f000307070b0e0a0b0b00030c090c030403060b0c0a0b0b0a090d0e000004080a0a0c0d07060b0e070003070908080a0a07070a09040003040407070303070703030300000000030300000303000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a376 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a376 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a376 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLLLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLLRLR.blank_if_entry
