import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-541,-359,10,7⟩,0x70ff1fe7fcff1fc3f,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.left,.left,.right,.right,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 956885252
def period : Nat := 130

def a0 : Packed := ⟨(-532,-354),.south,0xb020800000000070c0106080d040200000005080d02000703010000020305080a0a050100000001010203050501000000000000010101010000000000000000000000⟩
def a64 : Packed := ⟨(-538,-358),.south,0xb020800000000080d0207080f070300000006090e04040a040200000203050a0d0c070301000001010204080a05010000000000010205050100000000000001010101⟩
def a128 : Packed := ⟨(-534,-354),.north,0xc040900000000080d03090b120803000000070c1106080d040200000305080d12100703010000020305080a0a05010000000101020305050100000000000001010101⟩
def a130 : Packed := ⟨(-533,-355),.south,0xc040900000000080e04090b120803000000070c1106080d040200000305080d12100703010000020305080a0a05010000000101020305050100000000000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a130 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a130 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a130 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRLLRRL.blank_if_entry
