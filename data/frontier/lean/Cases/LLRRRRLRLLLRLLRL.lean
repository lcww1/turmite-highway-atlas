import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-306,-405,9,7⟩,0x303f1fffffffffff,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.right,.left],by decide⟩,(0,-2)⟩
def clock : Nat := 444480118
def period : Nat := 156

def a0 : Packed := ⟨(-299,-399),.south,0x508000000000000000204080c0c00000000000205080a0a0601000000020406070401000000000202010100000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-305,-405),.south,0x609000000000000000205090c0c000000000002070a0b0b0702000001060a09090702000001040706050401000000010102030201000000000000000000⟩
def a128 : Packed := ⟨(-305,-403),.north,0x70a00000000000001060a0b0d0d0000000104080b0d0d0c0802000103080c0b0b0802000001040708070401000000010204050301000000000101010100⟩
def a156 : Packed := ⟨(-299,-401),.south,0x70a00000000000002070a0b0d0d0000000205080b0d0d0c0802000204080c0c0c080200000205080a0a0601000000020406070401000000000202010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a156 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a156 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a156 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLRLLRL.blank_if_entry
