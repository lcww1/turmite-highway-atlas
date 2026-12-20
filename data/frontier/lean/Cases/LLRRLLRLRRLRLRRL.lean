import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRLRRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨116,-553,7,6⟩,0x3f7efdffffe,⟨[.left,.left,.right,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(1,-1)⟩
def clock : Nat := 701465852
def period : Nat := 118

def a0 : Packed := ⟨(118,-548),.south,0x105090d0400000105090d010000010206090d00000001020506040000000101000000000000000000⟩
def a64 : Packed := ⟨(118,-550),.south,0x102050a1006000104080d1405000104070b0d0f00010204050606040001010202000000000000000000⟩
def a118 : Packed := ⟨(119,-549),.south,0x102060b1006000105090d1405000105090d111200010206090d0d060001020506040200000101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a118 54 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a118 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a118 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRLRRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLRRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRLRRLRLRRL.blank_if_entry
