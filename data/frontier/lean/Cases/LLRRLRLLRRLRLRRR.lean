import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨617,-250,9,6⟩,0x3fdfeffffff198,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.right,.right],by decide⟩,(1,1)⟩
def clock : Nat := 919828477
def period : Nat := 106

def a0 : Packed := ⟨(617,-248),.east,0x1010101010101000001040404040505020001040908070a0a070001040a0d0b000000000100000c00000000⟩
def a64 : Packed := ⟨(625,-248),.east,0x20303020202010000030908050607060300040a0d0a090b0b080104070c100d000000010200000d01000000⟩
def a106 : Packed := ⟨(618,-247),.east,0x1010101010101010001040404040505020001040908070a0a070401040a0d0b0b0c0c090104070c100d000000010200000d01000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a106 42 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a106 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a106 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLRRR.blank_if_entry
