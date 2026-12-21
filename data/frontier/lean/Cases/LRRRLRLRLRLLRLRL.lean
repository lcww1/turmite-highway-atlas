import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1271,-1114,8,11⟩,0xfcfffffefffffffefefc78,⟨[.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left],by decide⟩,(3,1)⟩
def clock : Nat := 7582570065
def period : Nat := 274

def a0 : Packed := ⟨(1271,-1106),.east,0x10101010100000001030405060000000102060b000000000102060b0b000000010406070600000001040606070000000103050600000000010306080000000000050800000000000004000000⟩
def a64 : Packed := ⟨(1273,-1112),.east,0x104040303000000040a0a080800000004060a0e000000000102070d0c0000000104070a0800000001040809080000000103060700000000010306090000000000050800000000000004000000⟩
def a128 : Packed := ⟨(1275,-1112),.west,0x104040303000001050a0a080800000308070a0e000000030705070d0c0000020507080a080000020506090a080000020506080800000002030508090000000101050800000000000004000000⟩
def a192 : Packed := ⟨(1275,-1106),.east,0x1030304040303000106090d0c08080001050a0b0d0e000001040706080d0c0001030507080a080001030506090a080001040606080800000104060608090000010304070800000001010105000000⟩
def a256 : Packed := ⟨(1277,-1106),.west,0x10303040403030101060a0d0c08080102060b0b0d0e000104060706080d0c0104060607080a080103050606090a080103060807080800000508090a090900000406060a0900000001020205000000⟩
def a274 : Packed := ⟨(1274,-1105),.east,0x10101010101000001030405060503030102060b0e0c08080102060b0b0d0e000104060706080d0c0104060607080a080103050606090a080103060807080800000508090a090900000406060a0900000001020205000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a274 18 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a274 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a274 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLRL
#print axioms TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRLRLRLRLLRLRL.blank_if_entry
