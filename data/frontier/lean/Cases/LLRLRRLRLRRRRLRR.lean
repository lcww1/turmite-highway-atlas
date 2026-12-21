import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLRRRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨976,727,11,11⟩,0x1ff3fe7fcffffffffffeff9fe3fc7e0,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right,.right,.right,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 3193068332
def period : Nat := 232

def a0 : Packed := ⟨(976,732),.north,0x202020202030405020000020504040405080602000001030504040406080700000103040504040408000000020404040506060000000002040404050700000000000103040405070000000000010306060000000000⟩
def a64 : Packed := ⟨(984,732),.north,0x2020202020304060300000205040404050808040000020405040404060a0900020404040506060509000002040404060808070000000206060406080800000000020405050507080000000000010307070000000000⟩
def a128 : Packed := ⟨(986,732),.north,0x2020101010100000000000205030303030404060300010305040404060908040001030405060605070a0901030404050708070509000103040405070808070000010306060608080800000002050506070607080000000202020407070000000000⟩
def a192 : Packed := ⟨(978,734),.south,0x2020202020202020000000205040404040604010000010305040404060604060301030405040404060908040204040405060605070a0902040404050708070509000103040405070808070000010306060608080800000002050506070607080000000202020407070000000000⟩
def a232 : Packed := ⟨(978,734),.north,0x202000002020202020304050200000205040404050806020000010305040404060807070301030405040404080d0a0402040404050606070a0b0902040404050708080609000103040405070808070000010306060608080800000002050506070607080000000202020407070000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLRRRRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRRRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRRRRLRR.blank_if_entry
