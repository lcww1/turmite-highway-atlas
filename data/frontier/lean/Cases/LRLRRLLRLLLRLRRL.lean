import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRLLRLLLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-444,-546,11,9⟩,0xf7fdffbff7f8ff1fe3fc7e0,⟨[.left,.right,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right,.left,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 618672636
def period : Nat := 188

def a0 : Packed := ⟨(-444,-538),.south,0x1040d080000010304050e0008090000000001050a0f0b060500000000010508070807020000000001050403040000000000000001030301000000000000000001010000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-436,-540),.south,0x2050e090000020405081202090a00000000030910140c060500000000020a0d080807020000000103080704040000000000010202040401000000000000000001010000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-438,-542),.north,0x2050e090001040505081202090a00010303040910140c060500010303040c0e0808070200000104070b0804040000000001040504050401000000000104030102010000000000000103020000000000000000000101000000000000⟩
def a188 : Packed := ⟨(-442,-540),.south,0x2050e0900010405050812030a0a00010303040a11140d080600010304050e1008090903000001050a0f0b06050000000001050807080702000000000105040304030200000000000103030101010000000000000101000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a188 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a188 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a188 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRLLRLLLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLRLLLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRLLRLLLRLRRL.blank_if_entry
