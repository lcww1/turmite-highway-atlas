import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨451,-216,8,14⟩,0x6070f0e0e0f8f8f8fcfffffffffe,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 285546132
def period : Nat := 212

def a0 : Packed := ⟨(454,-208),.south,0x10400000000000001040000000000000200000000000000020000000000000002020500000000000306090000000000030705000000000002030106000000000000040909090000000206070605000000020303020100000000000000000000000000000000⟩
def a64 : Packed := ⟨(454,-214),.north,0x104000000000000010400000000000002000000000000000200000000000000020306000000000003070a0000000000030806000000000205040106000000020301050a0a0a0000000308090907000002050505050300000205040101010000000202000000⟩
def a128 : Packed := ⟨(456,-216),.south,0x104000000000000010400000000000002000000000000000200000000000000020306000000000003070a0000000000040a07000000000207060207000002050401060b0a0a020301050a0a0a07000003080909070300020506060503010002020202010100⟩
def a192 : Packed := ⟨(458,-206),.north,0x202000000000000030505000000000003050500000000000305000000000001020300000000000001030306000000000004080a0000000202050b07000000030609070207000003070502070b0a0a020301060b0a0a07000004090909070300020607060503010002030302010100⟩
def a212 : Packed := ⟨(456,-210),.south,0x202000000000000030505000000000003050500000000010405000000000001040500000000000205050306000000020305080a0000000202050b07000000030609070207000003070502070b0a0a020301060b0a0a07000004090909070300020607060503010002030302010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRRL.blank_if_entry
