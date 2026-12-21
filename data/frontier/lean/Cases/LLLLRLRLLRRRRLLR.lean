import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLRRRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨204,-833,9,7⟩,0x303fffffffffffff,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.right,.right,.right,.left,.left,.right],by decide⟩,(0,-2)⟩
def clock : Nat := 3176214240
def period : Nat := 220

def a0 : Packed := ⟨(204,-828),.south,0x70e00000000000000030900000f0c06030000040a0d0c070200000002090a06030000000002020404000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(210,-828),.south,0x80f00000000000000040a0000100d07040002090d0d0d0903000002070d0b07040000000003070907020000000000040402020000000000000000000000⟩
def a128 : Packed := ⟨(208,-828),.north,0x80f00000000000002080f0300100d070402070e12100d0903000003080f0e08040000000003080b08020000000002070704020000000002020202000000⟩
def a192 : Packed := ⟨(208,-832),.north,0x80f00000000000002080f0303130f090402070e1212120e07020003080f0f0d0a0402000003090d0b060200000002080805030000000002020303000000⟩
def a220 : Packed := ⟨(204,-830),.south,0x80f00000000000002080f0303130f090402070e1313130f090400030910100f0c06030000040a0d0c070200000002090a06030000000002020404000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a220 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a220 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a220 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLRRRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRRRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRRRRLLR.blank_if_entry
