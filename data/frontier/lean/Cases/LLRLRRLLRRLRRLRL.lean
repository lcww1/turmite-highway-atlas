import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨172,-444,9,8⟩,0x1f9fcffff7f9fcfe3f,⟨[.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 177394404
def period : Nat := 164

def a0 : Packed := ⟨(180,-440),.south,0xa060301000000000d090503010000000007090805020000040707080905020000000508060505020000000003030202020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(174,-442),.south,0xb070301000000000e0a06050402000000080a0908060200050808090b07030100000609070606050301000003040303060401000000000101020200000000000000000000⟩
def a128 : Packed := ⟨(176,-444),.south,0xb070402020200000e0a07060505020000080a0b0a060301050808090c09050301000609070608080502000003040406080502000000000304040502000000000002020202⟩
def a164 : Packed := ⟨(178,-442),.south,0xb070402020200000e0a07060505020000080a0b0a0603010508080a0d0905030100060a080709080502000004070708090502000001050806050502000000020303020202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a164 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a164 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a164 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRRLRL.blank_if_entry
