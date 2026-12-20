import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRRLLRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-338,123,6,8⟩,0x7df7df7ffef0,⟨[.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 187776709
def period : Nat := 90

def a0 : Packed := ⟨(-333,124),.west,0x101010000000404020100000806040100000f0b03010000030b030100040d060001000f0700000000⟩
def a64 : Packed := ⟨(-335,126),.east,0x101010100000204040100000608050200000b0e0a02000010110a020000030c050200050e07000100100800000000⟩
def a90 : Packed := ⟨(-334,125),.west,0x101010100000204040201000608060401000b0f0b03010010130b030101040d060401060f07000201100800000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a90 26 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a90 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a90 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRRLLRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLLRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRLLRLLLLR.blank_if_entry
