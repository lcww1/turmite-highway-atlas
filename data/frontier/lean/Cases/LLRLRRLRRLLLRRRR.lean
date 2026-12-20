import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨462,-127,9,10⟩,0x3f9ffffffbfdfcfe7c1e030,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 219536907
def period : Nat := 208

def a0 : Packed := ⟨(466,-127),.east,0x2020202000000000002050403000000000002060805000000000002060b00000000020202060a0000000003070800000000000003090d00000000000000050b00000000⟩
def a64 : Packed := ⟨(466,-121),.east,0x202010102020000010407040305020000010305070605000000000103070a06000002020103060b00000002050302060a00000000040808000000000000030a0e00000000000000050c00000000⟩
def a128 : Packed := ⟨(470,-123),.east,0x202010102020000010407040305020000010409090605000101010407090a06000104060503060b000002060b0803060a00000204080b09000000000001040a0e00000000000000050c00000000⟩
def a192 : Packed := ⟨(468,-125),.east,0x2020202000000000002050403020202000002060805040502000002060b0a060500020202060a0b0a06000307080606090c000003080c0904070b00000204080c09000000000001040a0e00000000000000050c00000000⟩
def a208 : Packed := ⟨(468,-125),.east,0x2020202000000000002050403020202000002060805040502000002060b0a060500020202060a0b0a06000307080606090c000003090d0904070b000002050b0e09000000000001060d0f00000000000000060d00000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRRLLLRRRR.blank_if_entry
