import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLLLLRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1077,-1689,11,9⟩,0x382786f9fffffffe7fcff87f,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 50539590057
def period : Nat := 364

def a0 : Packed := ⟨(-1069,-1682),.west,0xc04020000000000070000020c030100000000040500070e0701000000050f05050900060200000002060f0d0f0409020000000002030706090a010000000000010102020101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1073,-1686),.east,0xc04020000000000080000020c030100000000060700070e07010000000a1608060a010703000001080c100e10070d0300000101020307060b0f030000000000010102020303000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1073,-1682),.west,0xc04020000000000080000030c030100000000060700080f07020100000a1608060a020c08010001080c100e100a120702000101020307090f0f050200000000010206050506010000000000010102020101000000000000000000000000⟩
def a192 : Packed := ⟨(-1073,-1686),.west,0xd06030000000000080000040f05020000000006070008110a030100000a1609070a030f0a010001080c1110110a1409020001010203080d121409020000000001020908090a010000000000010102020101000000000000000000000000⟩
def a256 : Packed := ⟨(-1073,-1688),.east,0xd06030000000000080000040f05020000000006070008110a030100000a1609070a04100a020101080c1111120c160b050101010203090f14180e040100000001020a0a0d0f040100000000010103040405010000000000000001010101⟩
def a320 : Packed := ⟨(-1075,-1688),.east,0xd06030000000000080000040f06030000000006070008130c040200000a1609070b06120c030101080c1113140c170e0701010102030b11141910060200000001020b0c0e12080200000000010206050709010000000000010102020101⟩
def a364 : Packed := ⟨(-1071,-1684),.west,0xd06030000000000080000040f06030000000006070008130c040200000b170a070b06120c030101090e1314150d170e0701010103050f15151910060200000002060f0d0f1409020000000002030706090a010000000000010102020101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a364 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a364 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a364 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLLLLRRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLLLRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLLLLRRRRR.blank_if_entry
