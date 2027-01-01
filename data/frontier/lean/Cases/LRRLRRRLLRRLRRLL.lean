import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRRRLLRRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1345,-2359,8,11⟩,0x60737f3e3f3f7f7f7fffdf,⟨[.left,.right,.right,.left,.right,.right,.right,.left,.left,.right,.right,.left,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 51267889947
def period : Nat := 196

def a0 : Packed := ⟨(-1340,-2349),.east,0xe0d000000000000060b0f000000000006060a0700000000000303020100000000030302010000000007040201000000070504020100000005020203010000000001010101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1342,-2357),.west,0xf0f000000000000080e10000000000007070b0801010000000303030301000000030302020100000007040202010000070504030301000006030306040100000205050404010000010303010101000000000000000000⟩
def a128 : Packed := ⟨(-1344,-2357),.east,0xf0f000000000000080e10000001010007070c0b04030100000305090a04000000030505060400000008050202020100080705030302010008050407040201000306050504010100010303010101000000000000000000⟩
def a192 : Packed := ⟨(-1344,-2353),.west,0xf0f000000000000080f11000001010007080e0d050301000004060b0e060000000406060a0600000009060303020100090906030302010009070507040201000409070504020101030505020203010101000001010101⟩
def a196 : Packed := ⟨(-1342,-2351),.east,0xf0f000000000000080f11000001010007080e0d060301000004060b0f070000000406060a0700000009060303020100090906030302010009070507040201000409070504020101030505020203010101000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRRRLLRRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRRRLLRRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRRRLLRRLRRLL.blank_if_entry
