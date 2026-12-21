import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLLLLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨668,470,9,13⟩,0x1fcffffff9fcffffff7fefe7f9fcf8,⟨[.left,.left,.left,.right,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 1311964826
def period : Nat := 376

def a0 : Packed := ⟨(669,471),.north,0x30300000000030300040000000001050704030000000001050908060b0c00000105080a0b0e0b00000105080a000a09000000030a0c0a0b00000000030a0d0b00000000030707070b0c000000030707060a0f00000000030a0b000000⟩
def a64 : Packed := ⟨(673,477),.south,0x3030000030300000206070404070000000206090808070000000003070908070c0c00000105080a0b0f0c00000105080a000b0a000000030a0c0b0c00000000030a0e0c00000000030707080c0c000000030707060b1000000000030a0b000000⟩
def a128 : Packed := ⟨(671,479),.north,0x30300000303000002060704050800000002060a0b0b0800000002060a0c09070c0c0002080a080a0b0f0c0003090b090a000b0a000304050b0c0b0c00000000030a0e0c00000000030707080c0c000000030707060b1000000000030a0b000000⟩
def a192 : Packed := ⟨(669,481),.north,0x303020200000303020608060200020607060b0c00000002060a0b0e0b00000002060a0c0a09100f0002080a080a0c130f0003090b090a000b0a000304050b0c0b0c00000000030a0e0c00000000030707080c0c000000030707060b1000000000030a0b000000⟩
def a256 : Packed := ⟨(673,475),.south,0x30300000000030300040704040301050704030709070301050908060b0c00000105080a0b0e0b00000105080a0c0a09100f00030a0b080a0c130f0003090b090a000b0a000304050b0c0b0c00000000030a0e0c00000000030707080c0c000000030707060b1000000000030a0b000000⟩
def a320 : Packed := ⟨(673,473),.south,0x30300000000030300040704040301050704030709070301050908060b0c00000105080a0b0e0b00000105080a0c0a09100f00030a0c0a0b0c130f00030a0d0b0b000b0a030707070b0c0b0c00030403050a0e0c00000000060a07080c0c000003090b08060b1000000304050b0b000000⟩
def a376 : Packed := ⟨(671,473),.north,0x30300000000030300040704040301050704030709070301050908060b0c00000105080a0b0e0b00000105080a0c0a09100f00030a0c0a0b0c130f00030a0d0b0b000b0a030707070b0c0b0c00030707060a0f0d000000030a0b090c110f000003090e0d090f1300000304070e0c000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a376 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a376 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a376 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLLLLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLLRLRLLLR.blank_if_entry
