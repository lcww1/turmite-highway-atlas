import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLRLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-511,-289,6,7⟩,0x18f3efff7cf,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 511116379
def period : Nat := 78

def a0 : Packed := ⟨(-506,-285),.west,0x8020000000701050100000c040b020100050a0d060100020306060100000101010100000000000000⟩
def a64 : Packed := ⟨(-508,-285),.west,0x9030000000804080200000d0710050100050c130a02010204090b0501000102050501000001010101⟩
def a78 : Packed := ⟨(-507,-286),.west,0x9030000000804080200000d0711050100060c140b020103050a0d0601000203060601000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a78 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a78 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a78 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLLRLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRLRRLRL.blank_if_entry
