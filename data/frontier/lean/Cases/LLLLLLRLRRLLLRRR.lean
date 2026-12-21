import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLRRLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-698,-376,8,7⟩,0x787c7effff7f3f,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.left,.left,.left,.right,.right,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 3047887608
def period : Nat := 166

def a0 : Packed := ⟨(-692,-370),.south,0x9010a04000000000f070008030000000f0b050d0502000a0106010f09020005070a080709020000030301010202000000000000000000⟩
def a64 : Packed := ⟨(-694,-374),.south,0xa020b05000000001008010a04000000110d06100803000a020c09130b030005080f0f0a09020000040402020202000000000000000000⟩
def a128 : Packed := ⟨(-694,-376),.south,0xa020b05000000001008010a04000000110d06100803000a020c09150d050205080f14100f090200040407070709020000000001010202⟩
def a166 : Packed := ⟨(-693,-371),.south,0xb030b05000000001109010a04000000120f07100803000b040f0b150d0502060a1116110f09020005070a080709020000030301010202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a166 38 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a166 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a166 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLRRLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRRLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRRLLLRRR.blank_if_entry
