import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRRLRLLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-332,716,8,8⟩,0xf0f0f8fc7e3f1f0e,⟨[.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left,.left],by decide⟩,(1,1)⟩
def clock : Nat := 2692555268
def period : Nat := 106

def a0 : Packed := ⟨(-330,716),.north,0x2020200000000000209090400000000020a0f0a0500000002050c020d0600000002060f0802070000000207050e0400000000020a0900⟩
def a64 : Packed := ⟨(-328,718),.south,0x2020202000000000209090400000000020a0f0a0500000002050c100b0600000002060d020e0700000002060f0803080000000207050f0500000000020b0a00⟩
def a106 : Packed := ⟨(-329,717),.north,0x2020202000000000209090400000000020a0f0a0500000002050c120d0600000002060f0812070000000207150e0408000000020a09100500000000040d0a00⟩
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
end TurmiteLean.Highways.Frontier.LLLLRRRRLRLLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLRLLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRLRLLLLLL.blank_if_entry
