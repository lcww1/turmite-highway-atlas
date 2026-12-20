import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLRRRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨392,425,7,7⟩,0x1fffffffffc40,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 568294815
def period : Nat := 98

def a0 : Packed := ⟨(398,425),.east,0x1010100010100010404000104050406080002050a0d09090003060a00000000000000000000⟩
def a64 : Packed := ⟨(396,427),.east,0x101010100000001040402000101020608050102050a09090a0104080f0f0a0a0104080c00000001000000000000⟩
def a98 : Packed := ⟨(399,426),.east,0x1010101010100010404020104050406080502050a0d09090a03060a100f0a0a0205090c00000001000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a98 34 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a98 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a98 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLRRRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRRLRRL.blank_if_entry
