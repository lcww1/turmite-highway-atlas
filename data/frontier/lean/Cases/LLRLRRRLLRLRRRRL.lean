import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRRLLRLRRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-5074,6422,7,9⟩,0x7effffffffcfc70e,⟨[.left,.left,.right,.left,.right,.right,.right,.left,.left,.right,.left,.right,.right,.right,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 93660737704
def period : Nat := 212

def a0 : Packed := ⟨(-5074,6424),.north,0x2020203030000020504050a0000010305050a0000010307090000000206080b0b00000003050a0000000000030b00⟩
def a64 : Packed := ⟨(-5068,6428),.north,0x20201010000000205030304030103060704060b0205050607060b02020204090b0000000206090d0c00000004070b0000000001040b00⟩
def a128 : Packed := ⟨(-5074,6428),.north,0x20202020202000205040407050101030504070a0601030607050a0e0205050709070b020202050a0b0000000206090d0c00000004070b0000000001040b00⟩
def a192 : Packed := ⟨(-5072,6428),.south,0x2020203030200020504050a070101030505090c0701030709060a0e020506090a070b020203080d0c000000030b0e0e0c000000080e0e0000000002080e00⟩
def a212 : Packed := ⟨(-5072,6426),.north,0x2020203030200020504050a0802010305050a0e0801030709070b0e0206080b0b070b0203050a0e0c000000030b0e0e0c000000080e0e0000000002080e00⟩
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
end TurmiteLean.Highways.Frontier.LLRLRRRLLRLRRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRRLLRLRRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRRLLRLRRRRL.blank_if_entry
