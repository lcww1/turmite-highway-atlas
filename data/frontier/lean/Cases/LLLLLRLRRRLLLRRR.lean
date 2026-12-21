import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLRRRLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨697,-24,7,10⟩,0xc3ef9f3f7fffffffe,⟨[.left,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 2701475704
def period : Nat := 178

def a0 : Packed := ⟨(698,-16),.south,0x200000000000004090c00000003060a0000000205090000000002080e050b00000208000503020002050c0f0d0c000003050808050000000202020200000000000000⟩
def a64 : Packed := ⟨(700,-22),.south,0x2000000000000050b0d00000003080c00000002050a01000000020810090d0000030b050b07030003081012110f00000305080b080000000202030300000000000000⟩
def a128 : Packed := ⟨(698,-24),.south,0x2000000000000050b0d00000003080c00000002050a01000000020810090d0000050d050b070300050f1513120f00030b0e0d0c080003030507050300000000010100⟩
def a178 : Packed := ⟨(699,-17),.south,0x204000000000002080c0d00000004090c00000003060a01000002050910090d0002080e050b07030208101513120f02050c0f0d0c080003050808050300000202020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a178 50 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a178 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a178 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLRRRLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRRRLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRRRLLLRRR.blank_if_entry
