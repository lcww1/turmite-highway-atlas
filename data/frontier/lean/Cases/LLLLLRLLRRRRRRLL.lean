import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨80,-461,11,10⟩,0xc078efcff8ff8ff0fe0fc1f81f,⟨[.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.right,.right,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 389335932
def period : Nat := 300

def a0 : Packed := ⟨(90,-454),.south,0xb0705000000000b070c00050e0500000000000b030b090e030303000000000a0409020b09030000000000090f05010700000000000000080e0e06000000000000000005050500000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(82,-456),.south,0xb0705000000000c080c00050e0500000000000c040b090f040404000000000b0509030d0a0300000000000a1005020901000000000000090f120b0100000000000000070a0d05000000000000000101050500000000000000000000000000⟩
def a128 : Packed := ⟨(84,-456),.south,0xb0705000000000c080c00050e0500000000000c040b0910050404000000000b0509040e0b0400000000000a1005030b02000000000000090f130e0603000000000000080c100a030000000000000205090903000000000000000303030300⟩
def a192 : Packed := ⟨(84,-458),.south,0x303000000000000000c0909030000000c080c0006110801000000000c040b0a150b0604000000000b050a0a140c0400000000000a1009070b020000000000000911150e0603000000000000080c100a030000000000000205090903000000000000000303030300⟩
def a256 : Packed := ⟨(80,-458),.south,0x303000000000000000c0909030000000c080c0006110801000000000c040b0a150b0705000000000b050a0a150e0500000000000a1009080d03020200000000091116100a07010000000000080d14100600000000000002080e0e06000000000000000505050500⟩
def a300 : Packed := ⟨(88,-456),.south,0x303000000000000000c0909030000000c0a0e0006110801000000000e070c0a150b0705000000000b070c0a150e0500000000000b130b090e030303000000000a1419120b09030000000000090f15110700000000000002080e0e06000000000000000505050500⟩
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
end TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRRLL.blank_if_entry
