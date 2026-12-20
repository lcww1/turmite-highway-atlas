import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-202,-467,8,14⟩,0x6078f8f8f8f8f8f8fcfffffffffe,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 244974462
def period : Nat := 212

def a0 : Packed := ⟨(-199,-455),.south,0x204000000000000010300000000000001030000000000000004000000000002020500000000000306090000000000030705000000000002030106000000000000040909090000000206070605000000020303020100000000000000000000000000000000⟩
def a64 : Packed := ⟨(-199,-465),.south,0x104050000000000010405000000000002050500000000000203050000000000020306000000000003070a0000000000030806000000000205040106000000020301050a0a0a0000000308090907000000020304050300000000000001010000000000000000⟩
def a128 : Packed := ⟨(-201,-465),.south,0x104050000000000010405000000000002050500000000000203050000000000020306000000000003070a0000000000040a07000000000207060207000002050401060b0a0a020301050a0a0a07000003070807050300000205050201010000000202000000⟩
def a192 : Packed := ⟨(-197,-457),.south,0x104050000000001020405000000000103050500000000010303050000000001030306000000000004080a0000000202050b07000000030609070207000003070502070b0a0a020301060b0a0a07000004090909070300020607060503010002030302010100⟩
def a212 : Packed := ⟨(-197,-457),.south,0x202000000000000030505050000000003050505000000000204050500000000010303050000000001030306000000000004080a0000000202050b07000000030609070207000003070502070b0a0a020301060b0a0a07000004090909070300020607060503010002030302010100⟩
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
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRRRRLR.blank_if_entry
