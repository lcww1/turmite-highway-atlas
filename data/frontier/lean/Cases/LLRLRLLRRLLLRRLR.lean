import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRRLLLRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-10,426,16,9⟩,0xfff3fff3fffffffffffffffdfff6f606000,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 164939171
def period : Nat := 304

def a0 : Packed := ⟨(4,427),.west,0x2020000020200000000000000000000020504040505040302020200000002030305080908080a0704050200000003070908080a0a0c0b0705040200000504000c0e0b0a0c0c09070505030000000a08000f0d0d0c0009060000000000000d0f00000000000000000000000000⟩
def a64 : Packed := ⟨(-4,431),.east,0x20200000202010100000000000202000205050505060504020202000002050403050a0c0a090a0704050200000205080a080a0e0d0d0b0705040200000706000d0f0d0d0e0d09070505030000000c0900100e0e0d0009060000000000000e1000000000000000000000000000⟩
def a128 : Packed := ⟨(-2,433),.west,0x1000000000000000000000000020200010303030303020202000202000205050506070709070405020002050403050a0c0a090b0b07050301000205080a080a0e0d0d0c0907050301000706000d0f0d0d0e0d0a090606040000000c0900100e0e0d000a070000000000000e1000000000000000000000000000⟩
def a192 : Packed := ⟨(-8,429),.east,0x202010102020101020200000002020002060505060503030502020200020505050709090a070405040202050403050a0c0a0a0c0b07050404020205080a080a0e0d0d0c0907050405020706000d0f0d0d0e0d0a090606040202000c0900100e0e0d000a070000000000000e1000000000000000000000000000⟩
def a256 : Packed := ⟨(0,431),.east,0x10100000000000000000000000203030404030302020200000002020104070707070907040502020200020506070709090b0b0705040202050403050a0c0a0a0c0c09070505030205080a080a0e0d0d0c0a09060607030706000d0f0d0d0e0d0a0a0706050302000c0900100e0e0d000a070000000000000e1000000000000000000000000000⟩
def a304 : Packed := ⟨(2,429),.west,0x2020000020200000000000000000000020504040505040302020200000002030305080908080a0704050202020003070908080a0a0c0b0705040202050504060c0e0b0a0c0c09070505030205090a080b0f0d0d0c0a09060607030706000d0f0d0d0e0d0a0a0706050302000c0900100e0e0d000a070000000000000e1000000000000000000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLRLRLLRRLLLRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLLLRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRRLLLRRLR.blank_if_entry
