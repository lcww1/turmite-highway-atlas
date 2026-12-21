import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRLRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1164,177,6,11⟩,0x3ffffffffffffffff,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right],by decide⟩,(2,0)⟩
def clock : Nat := 4354343863
def period : Nat := 196

def a0 : Packed := ⟨(1164,183),.east,0x101000000010204000000010407000000010407000001020508000001040609000000050b0f000000040c0f000000020709000000010507000000010102⟩
def a64 : Packed := ⟨(1166,179),.west,0x101020200000104050500000206080800000206080800000206080900000206080a000001070c0f000001060d0f000001030809000001020507000000010102⟩
def a128 : Packed := ⟨(1168,179),.east,0x1010202000001040505000002060808000002060808000002060809000002070a0b0000020b10100000040b1010000006090b0b000105070909000101020303⟩
def a192 : Packed := ⟨(1166,183),.west,0x1010202000102040505000104070808000104070808010205070809010406080a0b00050b0f101000040c0f1010000207090b0b000105070909000101020303⟩
def a196 : Packed := ⟨(1166,183),.east,0x1010202000102040505000104070808000104070808010205080909010406090b0b00050b0f101000040c0f1010000207090b0b000105070909000101020303⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLLRLRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLRLLLLR.blank_if_entry
