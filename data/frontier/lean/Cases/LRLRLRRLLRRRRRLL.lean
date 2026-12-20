import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨734,54,9,9⟩,0x1fefffffffffffff3f878,⟨[.left,.right,.left,.right,.left,.right,.right,.left,.left,.right,.right,.right,.right,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 537933367
def period : Nat := 180

def a0 : Packed := ⟨(734,57),.east,0x101000001000000010404010103000001030304040403000001020204080804000000000409090000000000010507090000000001030303000000⟩
def a64 : Packed := ⟨(740,61),.east,0x2010000010100000003040100020300000002060603040500000104050707070500010303050709090500010201060b090000000000020607090000000001030303000000⟩
def a128 : Packed := ⟨(734,59),.west,0x10100000000000001040401000001010103030404010002030102010206060305050000020606070809060001040506080a0a0601030302080d0a00000102010409090a0000000002040404000000⟩
def a180 : Packed := ⟨(736,59),.east,0x1010000010100000104040101030301010303040404030304010202040808040606000004090909090a0600010507090b0b0a06010303030a0e0a00000102010409090a0000000002040404000000⟩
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
end TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRLLRRRRRLL.blank_if_entry
