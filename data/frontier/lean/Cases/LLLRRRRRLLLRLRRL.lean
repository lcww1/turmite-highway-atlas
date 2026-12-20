import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨519,211,10,11⟩,0x603e1f8ff3fefffffffbfeffbfc,⟨[.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.left,.right,.left,.right,.right,.left],by decide⟩,(1,-1)⟩
def clock : Nat := 625239763
def period : Nat := 158

def a0 : Packed := ⟨(522,219),.east,0x100000000000000000003070b00000000000002040809000000000001030606090f00000000010506060b0d0f0000000305060a0b0e0e0f000204060a0b0d0d0e0f0002060a0a0b0c0b0c00000207070707070806000002020202020202020000000000000000000000⟩
def a64 : Packed := ⟨(528,213),.east,0x100000000000000000003080c00000000000002050a0b0000000000010307080b1000000000010506070c0e100000000305060a0b0e0f10000204060a0b0d0d0f100002060a0a0b0c0c0d00000409090909090906000105050505050503020001010101010101010000⟩
def a128 : Packed := ⟨(526,217),.west,0x100000000000000000003080c00000000000002050a0b0000000000010307080b1000000001010506070c0e100000010405060a0b0e0f10000305060a0b0e0e0f100204060a0b0d0d0e0f0002060a0a0b0c0b0c09000207070707070806030002020202020202020000⟩
def a158 : Packed := ⟨(523,218),.east,0x10200000000000000000105090c00000000000003070b0b0000000000020408090c1000000001030606090f0f100000010506060b0d0f0f10000305060a0b0e0e0f100204060a0b0d0d0e0f0002060a0a0b0c0b0c09000207070707070806030002020202020202020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a158 30 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a158 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a158 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLLLRLRRL.blank_if_entry
