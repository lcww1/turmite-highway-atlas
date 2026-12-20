import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-462,-76,8,12⟩,0x3c1e3f7f7fffff3f3f7f7f3f,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 687660990
def period : Nat := 332

def a0 : Packed := ⟨(-457,-65),.south,0x80501000000000000040100000000000d040201000000020e09050100000003000d060200000c04020d08020000080c030e0602000000000c0c050200000000050506010000000102020101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-459,-73),.south,0x9060201000000000007050100000000120c0602000000021411080200000004010f080200000c05030d08020000080c040f0602000000000c0e070200000000050607010000000102020101000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-459,-67),.north,0x9060201000000000007050100000000120c06020000000214120902000000040110090200000c05030e09030100080c04100905010000000c120c0401000000070b0c040100000205040405010000010101010101000000000000000000⟩
def a192 : Packed := ⟨(-455,-71),.south,0x9060201000000000007050201000000120c08050100000215140b040100000502120c0401000d0603100d060200080c04120d08020000000c130e0602000000080c0c050200000206050506010000010102020101000000000000000000⟩
def a256 : Packed := ⟨(-459,-75),.north,0x9060201000000000007050201000000120c08050100000215140b040100000503130c0401000d0705110d060200090d05130d08030100000c140f0805010000080c110b0401000206060a0c040100010103030405010000000001010101⟩
def a320 : Packed := ⟨(-457,-69),.north,0x9060201000000000007050201000000120c08050100000215140b040100000503140d0402010d0706120e090501090d0513100d060200000c14120d08020000080c130e0602000206080c0c050200010206050506010000010102020101⟩
def a332 : Packed := ⟨(-459,-67),.south,0x9060201000000000008060201000000130d08050100000317150b040100000605150d0402010d0706120e090501090d0513100d060200000c14120d08020000080c130e0602000206080c0c050200010206050506010000010102020101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a332 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a332 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a332 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLL.blank_if_entry
