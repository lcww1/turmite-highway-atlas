import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLRLLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-555,-798,8,7⟩,0x607ffffffffff,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.right,.left,.right,.right],by decide⟩,(0,-2)⟩
def clock : Nat := 2729992949
def period : Nat := 180

def a0 : Packed := ⟨(-553,-792),.west,0x50f000000000000040b030105080a000108010102060708090401000101030302020000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-549,-796),.east,0x710000000000000070e030105080a01030a02010206090d0d0602000104080907050100000303020201010000000000000000⟩
def a128 : Packed := ⟨(-553,-794),.east,0x7100000000000000710050206090b01030e050206090a0e0e0803010507090c0a050101020505050502010001010101010100⟩
def a180 : Packed := ⟨(-553,-794),.west,0x7100000000000000710050206090b02050f050206090b12140b030105080a1011080101020607080904010001010303020200⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLRLLRLLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRLLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRLLRLRR.blank_if_entry
