import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1565,-2650,8,8⟩,0x183efeffffffffff,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right,.right,.right],by decide⟩,(0,-2)⟩
def clock : Nat := 85257912726
def period : Nat := 180

def a0 : Packed := ⟨(-1561,-2643),.south,0x300000000000000020f09050002070d0c090704000105090a060302000102040504020000000101020200000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1559,-2645),.north,0x40100000000000002100b060002070e0e0b0a060002060b0d090604010203060706050201000204050402010000000202010100000000000000000000⟩
def a128 : Packed := ⟨(-1561,-2647),.north,0x50200000000000104110b0600030910100c0a060003090e0f0a06040102070c0a07050201010509090502010001020404020100000001010101000000⟩
def a180 : Packed := ⟨(-1561,-2645),.south,0x50200000000000205120c0600030a1213100c0600030a10120f09050202070d0c090704020105090a0603020001020405040200000001010202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLLRRR.blank_if_entry
