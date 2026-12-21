import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRRRRLLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨709,-116,9,13⟩,0x1fffffffffffffffbf9fcfe7f0f878,⟨[.left,.left,.left,.right,.left,.right,.right,.right,.right,.right,.left,.left,.left,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 1408745565
def period : Nat := 304

def a0 : Packed := ⟨(709,-108),.east,0x2020101000000000205070404000000000207090909000002020104090c0d000002060403070b00000002070a0804000000000205080b08000000000002050b0e00000000000206090d00000000000203040a0000000000000104000000⟩
def a64 : Packed := ⟨(713,-112),.east,0x20201010000000002050704040000000002070a0a0a0000030301040a0e0e000003080503080c00000003090b0a060000000003070b0f09000000000003091010000000000003090e1000000000000305060b0000000000000104000000⟩
def a128 : Packed := ⟨(713,-108),.west,0x20201010000000002050704040002020203070a0a0a0002060502040a0e0e000104080604080c000001040a0d0c070000000206090d100a0000000203040a1110000000000104090f1100000000020606070c0000000002020205000000⟩
def a192 : Packed := ⟨(715,-110),.east,0x20202020000000002050707040100000002070a0b060400020202050a0d0b0a0002060502060c0e0e000104090705080c000001040b0e0c070000000206090d100a0000000203040a1110000000000104090f1100000000020606070c0000000002020205000000⟩
def a256 : Packed := ⟨(715,-108),.west,0x30303030000000003070909050102020003090c0c060402060303070b0d0b0a02070a0804060c0e0e0205080b0805080c000002050b0e0c070000000206090d100a0000000203040a1110000000000104090f1100000000020606070c0000000002020205000000⟩
def a304 : Packed := ⟨(711,-106),.east,0x2020101020200000205070404060200000207090909070202020104090c0d080502060403070b0e0c0a02070a0804060c0e0e0205080b0805080c000002050b0e0c070000000206090d100a0000000203040a1110000000000104090f1100000000020606070c0000000002020205000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a304 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a304 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a304 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRRRRLLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRRRLLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRRRLLLLRR.blank_if_entry
