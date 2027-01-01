import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1532,-517,9,11⟩,0xc3f1f8fc7e3fdfeffffffdfe,⟨[.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.right,.right,.right,.left,.left],by decide⟩,(1,-1)⟩
def clock : Nat := 12878082313
def period : Nat := 146

def a0 : Packed := ⟨(1533,-516),.east,0x708000000000001050605070000000001030506070000000001030506090000000001040406080000000001020403070f01000000010101050c0e00000000000001060906000000000000020302000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1539,-512),.east,0x90a0000000000010608070800000000020405070800000000020405070a0000000002050407090000000002040505081002000001040303080e0f00000101010204080906000000000102040402000000000001010100000000000000000000⟩
def a128 : Packed := ⟨(1533,-514),.east,0x90a0000000001030708070800000001050605070800000001030506070a00000001030506090900000001040406080a10020001020403070f110f0000010101050a0c0a07000000000103050503000000000001010100000000000000000000⟩
def a146 : Packed := ⟨(1534,-517),.east,0x90a0000000001030708070800000001050605070800000001030506070a00000001030506090900000001040406080a10020001020403070f110f0000010101050c0e0b07000000000106090603000000000002030200000000000000000100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a146 18 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a146 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a146 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRLL.blank_if_entry
