import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-484,38,9,7⟩,0x603d9feffbfcfe3f,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 335491415
def period : Nat := 66

def a0 : Packed := ⟨(-476,43),.west,0x8010000000000000003060a03000501000001010308010903010000000102060b070100000000010206060100000000000101010100000000000000000000⟩
def a64 : Packed := ⟨(-476,41),.east,0x9020000000000000004080d0400060200000103060a030c05010000010103080d0903010000000102060b0701000000000102060601000000000001010101⟩
def a66 : Packed := ⟨(-477,42),.west,0x9020000000000000004080d0400060200000203060a030c05010001010103080d0903010000000102060b0701000000000102060601000000000001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a66 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a66 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a66 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLLLLR.blank_if_entry
