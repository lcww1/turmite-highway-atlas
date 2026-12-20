import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLRRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-443,-14,9,8⟩,0xffffffffffbfcfe7f,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.right,.right,.right,.left,.right,.left],by decide⟩,(-2,0)⟩
def clock : Nat := 430471301
def period : Nat := 188

def a0 : Packed := ⟨(-435,-10),.west,0x60605040201010000010e0c07050401000006020e080704010000030e0a090702010000000908070401000000000004020100000000000001010000000000⟩
def a64 : Packed := ⟨(-437,-12),.west,0x8080504020101000004120d0806040100000806110a090502000004120e0a0905020000000b0a080604010000000005040201010000000002020000000000⟩
def a128 : Packed := ⟨(-437,-10),.east,0x8080504020101000004120e0c0a05020100080614120d060401000414130e0a06040100000d0d090805020100000005050402010000000002020101000000⟩
def a188 : Packed := ⟨(-437,-10),.west,0x2020000000808060605040201010414110e0c07050401080816120e080704010414130e0a09070201000d0d090807040100000005050402010000000002020101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLRRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRRRLRL.blank_if_entry
