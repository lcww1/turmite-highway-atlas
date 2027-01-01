import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1478,1746,10,9⟩,0x3fcfffffffbf8fc3fc3e0c0,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 22725142060
def period : Nat := 268

def a0 : Packed := ⟨(1480,1748),.north,0x2020203030200000001050905060c0800000001050a0c0c00000000000002060e0000000000000001070c0e0200000000000106080800000000000000000000000000⟩
def a64 : Packed := ⟨(1482,1752),.north,0x202010101010000000002050304060402000000020609090a0c0800000002060a0e0e00000000000103060e00000000000001030a0e0f03000000000205090a0900000000000202000000000000⟩
def a128 : Packed := ⟨(1482,1752),.south,0x20201010000000000000205030304030200000000040807080b080200000003090c0c0f0f0800000002060a101000000000000103060e00000000000001030a0e0f03000000000205090a0900000000000202000000000000⟩
def a192 : Packed := ⟨(1484,1750),.north,0x2020101010100000000020503040604020202000004080a0c0d0a05020000030a0f0f111109000001060a0c111000000000010608070e00000000000002040a0e0f03000000000205090a0900000000000202000000000000⟩
def a256 : Packed := ⟨(1482,1754),.north,0x2020202020200000001050905050b0802020201050a0c0c0f100a05020002060e120f111109000001070c0d111000000000010608070e00000000000002040a0e0f03000000000205090a0900000000000202000000000000⟩
def a268 : Packed := ⟨(1482,1750),.north,0x2020203030200000001050905060c0802020201050a0c0c10110a05020002060e1210121109000001070c0e121000000000010608080f00000000000002040a0e0f03000000000205090a0900000000000202000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a268 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a268 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a268 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRLLRRRR.blank_if_entry
