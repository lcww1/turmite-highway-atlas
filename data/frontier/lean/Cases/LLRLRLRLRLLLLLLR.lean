import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨182,-379,9,11⟩,0x403078f87c3f9feff7fffffc,⟨[.left,.left,.right,.left,.right,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 160894535
def period : Nat := 184

def a0 : Packed := ⟨(186,-369),.east,0x20000000000000000020900000000000206060a0000000000000609000000000000000609000000000000020606070800000000020202080c0800000000000205080700000000000202020200000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(188,-373),.east,0x30000000000000000030a00000000000206070b000000000000070a00000000000202090b000000000002050808080800000002050302090d0800000202010305090800000000020503030502000000020201010202000000000000000000⟩
def a128 : Packed := ⟨(186,-377),.east,0x30000000000000000030a00000000000206070b000000000000070a00000000000203090b0000000000030608080909000000030603030a0e09000002040505050a0900000001070a07050502000002050807020202000002020202000000⟩
def a184 : Packed := ⟨(188,-371),.east,0x30000000000000000030a00000000000207070b000000020202090a000000000206060a0b0000000000060908080909000000060904040a0e09000206060708060a0900020202080c08050502000002050807020202000002020202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a184 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a184 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a184 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLRLLLLLLR.blank_if_entry
