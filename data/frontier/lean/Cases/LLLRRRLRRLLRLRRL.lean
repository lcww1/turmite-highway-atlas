import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨520,325,9,9⟩,0x1fcff7fbf9fe7f87c1804,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 749211983
def period : Nat := 114

def a0 : Packed := ⟨(522,325),.east,0x20202020000000003040606040301000003070709070500000002060b0b0a0907000002040c010c0c0b08000000000f030d0e0e000000000000050000000000000000010000⟩
def a64 : Packed := ⟨(526,329),.east,0x101010100000000010205050302000000010507090704030100010509090a080600000103090f0c0b0a08000002060f030d0d0c080000000010050e0e0e000000000001060000000000000000020000⟩
def a114 : Packed := ⟨(523,326),.east,0x20202020000000003040606040301010003070709070505020002060b0b0a0907000002040c110c0c0b08000003070f030d0e0e090000000010050f100f000000000001070000000000000000020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a114 50 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a114 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a114 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLLRLRRL.blank_if_entry
