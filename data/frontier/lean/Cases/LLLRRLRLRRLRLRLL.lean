import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLRRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-102,-633,9,8⟩,0x383cfcffffffbf9f8,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 1287686168
def period : Nat := 180

def a0 : Packed := ⟨(-102,-626),.south,0xc060500000000000c04020b000002040b030f0900000002070d0c070301000003090704030000000003030202000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-98,-630),.south,0xc070600000000000c05030b000003060c041009000002040a120e0703010002070c0a06030000000309070403000000000303020200000000000000000000000000⟩
def a128 : Packed := ⟨(-96,-630),.south,0xd090700000000000c07060c000003060c05120a000002050c1411090301010308100e0805010001060c090503010100010606030200000000010101010000000000⟩
def a180 : Packed := ⟨(-100,-628),.south,0xd090700000000000d09070c000003060c06150c000003060c14120b050202040b130f0905020102070d0c0703010100030907040300000000030302020000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLRRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLRRLRLRLL.blank_if_entry
