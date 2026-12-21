import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨512,574,11,11⟩,0x1e03e07e0fe1fe3fe7feffc7f8ff87f,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 1089327776
def period : Nat := 224

def a0 : Packed := ⟨(514,574),.north,0x101010100000000000000010404020100000000000001040706030100000000000104070908040100000000010508090a09050100000001050a0a090a0a070000000104070a0a090a0c000000010102080c0c0b0b0d0000000002060b0e0d0c0d⟩
def a64 : Packed := ⟨(518,580),.south,0x101010100000000000000010405030100000000000001040806020100000000000104060707040100000000010406080a09050100000001020609090a0a070200000001050a0a090a0c090000000104070a0a090b0d000000010102080c0c0c0d0e0000000002060b0e0e0e0e⟩
def a128 : Packed := ⟨(514,578),.south,0x202010100000000000000030605030100000000000003060807030100000000000306070908040100000000030708090a0906020000000205090a090a0b080200000002070b0a090b0d090000000104080b0b0b0d0e0000000101030a0d0d0e0e0e0000000003070b0e0e0e0e⟩
def a192 : Packed := ⟨(518,574),.south,0x101010100000000000000010404020100000000000001040706030100000000000104070908040100000000010508090a09050100000001050a0a090a0a070200000104070a0a090a0c090200010102080c0a090b0d0900000002060a0c0b0b0d0e0000000203050b0d0d0e0e0e0000000003070b0e0e0e0e⟩
def a224 : Packed := ⟨(516,576),.north,0x101010100000000000000010404020100000000000001040706030100000000000104070908040100000000010508090a09050100000001050a0a090a0a070200000104070a0a090a0c090200010102080c0c0b0b0d0900000002060b0e0d0c0d0e0000000203060e12100e0e0e00000000040a0f100e0e0e⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLLLRLRR.blank_if_entry
