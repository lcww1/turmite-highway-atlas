import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLLRRLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1353,2446,9,8⟩,0xff7fffffefe7e1f010,⟨[.left,.right,.left,.left,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 93407098393
def period : Nat := 204

def a0 : Packed := ⟨(1357,2446),.east,0x1010101010202000002040202020500000002050705050000000001030a0e000000000001030801000000000000000600000000⟩
def a64 : Packed := ⟨(1355,2450),.west,0x101010101020201010304020202050703010305050203050800000103060907060000000001040d10000000000001040a02000000000000000700000000⟩
def a128 : Packed := ⟨(1359,2452),.west,0x101000000000000000204010101010202010205050202020507030103060906050708000001040d100a0800000000030a1211000000000002070c02000000000000000700000000⟩
def a192 : Packed := ⟨(1359,2448),.west,0x1010101010202010002040202020507030102050705050708070301030a0e0a080708000103060f110a0800000102030a1211000000000002070c02000000000000000700000000⟩
def a204 : Packed := ⟨(1359,2448),.east,0x1010101010202010002040202020507030102050705050708070301030a0e0a0807080001030811110a0800000103060c1211000000000103070c02000000000000000700000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLLRRLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLRRLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLLRRLLLLRL.blank_if_entry
