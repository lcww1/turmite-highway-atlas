import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2157,1770,10,9⟩,0x3fcff3fefffffffbfcfa0c0,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 76259471495
def period : Nat := 162

def a0 : Packed := ⟨(2160,1771),.east,0x1010100000000000001020404020000000001020507070502000001020406090b09060001020507080b0f0f00000104080d0f0d0f0000000104080f000000000000000206000000000000⟩
def a64 : Packed := ⟨(2164,1773),.east,0x20201000000000000020405040200000000020306090806030000020406090e0f0b07000204080b0b0e1310000002050a0f0f0e100000000104080f000100000000000206000000000000⟩
def a128 : Packed := ⟨(2162,1775),.east,0x1010101000000000001020404020000000001020507070502000001020405090b09060301020506060a0f0f0b07010407090b0b0e1310000104070b0f0f0e100000010205090f000100000000000206000000000000⟩
def a162 : Packed := ⟨(2161,1772),.east,0x1010101000000000001020404020000000001020507070502000001020406090b09060301020507080b0f0f0b070104080d0f0d0f1310000104080f13100f1000000102060b10000100000000000307000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a162 34 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a162 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a162 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLLLR.blank_if_entry
