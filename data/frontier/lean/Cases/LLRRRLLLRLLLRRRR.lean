import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨425,146,5,12⟩,0xf7ffffffffffbde,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.left,.left,.right,.right,.right,.right],by decide⟩,(2,0)⟩
def clock : Nat := 217061833
def period : Nat := 196

def a0 : Packed := ⟨(425,156),.east,0x2040000020306000002050900000106090000010809000001080b000001070a000002080a000002060000000104000000010100⟩
def a64 : Packed := ⟨(427,148),.east,0x101000001030506000105070800010507090001030709000102090a0001040b0c0001040a0b0001040a0b000104080000010204000000010100⟩
def a128 : Packed := ⟨(427,152),.west,0x10100000103050601020608080104090a0a0105080a0a0105050a0a0104060b0c0104060a0b0104060a0b010206090000010305000000010100⟩
def a192 : Packed := ⟨(427,156),.west,0x10100000203050602030608080205090a0a0106090a0a0108090a0a01080b0c0c01070a0b0b02080a0b0b02060a0a0001040606000101020200⟩
def a196 : Packed := ⟨(427,156),.east,0x20200000204060602030608080205090a0a0106090a0a0108090a0a01080b0c0c01070a0b0b02080a0b0b02060a0a0001040606000101020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRRRR.blank_if_entry
