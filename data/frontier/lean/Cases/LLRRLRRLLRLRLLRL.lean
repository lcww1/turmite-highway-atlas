import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLLRLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1266,-1260,9,9⟩,0x1f8fe7ffffffffffffff0,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.right,.left],by decide⟩,(2,0)⟩
def clock : Nat := 17861829431
def period : Nat := 204

def a0 : Packed := ⟨(1266,-1259),.east,0x10102040000000001020508090b0b00000104070d0e00020000010306090d01020000010306080c0001000001040508090c0e000001010204050707000000000000000000⟩
def a64 : Packed := ⟨(1268,-1253),.west,0x1010000000000000102040400000000010205090a0c0c00000105080d10030300000204080d10030300000204080c0f03030000010507090a0f10000001020405050708000000010100000000⟩
def a128 : Packed := ⟨(1270,-1253),.west,0x10100000000010102020405000000010406080b0b0c0c0002050b0d10120303000205080b0f12030300010405090d0f03030001020507090a0f10000001020405050708000000010100000000⟩
def a192 : Packed := ⟨(1268,-1259),.west,0x20200000000010102040505000001020508090b0b0c0c0104070d0e10120303010306090d11120303010306080c0f10030301040508090a0b0f10010102040506050708000000020200000000⟩
def a204 : Packed := ⟨(1268,-1259),.east,0x20200000000010102040505000001020508090b0b0c0c0104070d0e10120303010306090d11120303010306080c1011030301040508090c0e1010010102040507070808000000020200000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRRLLRLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRLRLLRL.blank_if_entry
