import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLRLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨862,1597,9,10⟩,0x3f1fcfe7f3f9fc7f9fc381e,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 27554521746
def period : Nat := 316

def a0 : Packed := ⟨(863,1597),.north,0x20202000000000002040707000000000204080a0a0000000002070a0f000000000002070b0106010c00000204090e030a0400000000040a0f00000000000002050b0600⟩
def a64 : Packed := ⟨(867,1601),.north,0x2020404020000000002070909070000000004090d0c0a0000000004090d12000000000002080c0207010c000002040a11050a0400000000050d1100000000000002050c0700⟩
def a128 : Packed := ⟨(865,1601),.north,0x20202020000000002040707040000000204080a0a0800000002070a0f0f0b00000002070a1017020000000204080d0509010c000002040a11050a0400000000050d1100000000000002050c0700⟩
def a192 : Packed := ⟨(867,1603),.north,0x20202020000000002040707040000000204090b0a0800000002070c110f0b00000002070a111a040000000204080d0810060d000002040a160e0f050000000006131600000000000003070d0700⟩
def a256 : Packed := ⟨(867,1605),.north,0x2020404020200000204080a090704000002070a0d0c0a08000002070a0d120f0b00000204080b111a040000000204080d0810060d000002040a160e0f050000000006131600000000000003070d0700⟩
def a316 : Packed := ⟨(865,1599),.north,0x20202020000000002040707040200000204080a0a0804000002070a0f100d09000002070b1116110c00000204090e131a0400000002040a0f0810060d000002050b160e0f050000000008151600000000000004080d0700⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a316 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a316 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a316 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLRLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLLRLLR.blank_if_entry
