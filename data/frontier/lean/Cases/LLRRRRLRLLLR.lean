import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨350,-206,8,11⟩,0xfefffffefefefcfcfcfcf8,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(2,0)⟩
def clock : Nat := 329063585
def period : Nat := 204

def a0 : Packed := ⟨(353,-206),.east,0x2060000000101020509000001040607090000000106090a000000000104080b000000000104080b000000000104080b000000000102080b000000000001050700000000000001000000⟩
def a64 : Packed := ⟨(353,-200),.east,0x20600000001010205090000010406070900000102070a0c0100000104070a0d0100000104070a0c0000000104070a0c0000000104060b0c000000010204080800000000010102000000⟩
def a128 : Packed := ⟨(355,-202),.east,0x1010000000000010406070000000103080a0a00000104080b0b00000103080c0d01000001050a0c0d01000001040a0c0c0000000104090c0c0000000106090c0c000000010406080800000000010102000000⟩
def a192 : Packed := ⟨(355,-200),.west,0x2020000000000020607070001010205090a0a01040607090b0b000106080a0c0d01000104070a0c0d01000104070a0c0c00000104070a0c0c00000102070a0c0c000000010406080800000000010102000000⟩
def a204 : Packed := ⟨(355,-206),.east,0x2020000000000020607070001010205090a0a01040607090b0b000106090a0c0d01000104080b0c0d01000104080b0c0c00000104080b0c0c00000102080b0c0c000000010507080800000000010202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRLLLR.blank_if_entry
