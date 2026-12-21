import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1365,-85,11,10⟩,0x3f8ff7fdffbfe7f8fe1f83f07c0,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 6853988468
def period : Nat := 240

def a0 : Packed := ⟨(1366,-76),.south,0x3090b0a01050400000002070a080d03030c0000010407070a0e0e0a000000010406090c0c08030000000102050a0c0803000000000001040807030000000000000104040200000000000000010101000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1372,-82),.south,0x3090b0a01060500000002070a090f04040d0000010407070c100f0b0000000205060a0d0c08030000000205090c0c0803000000000104090c08030000000000010307070300000000000001040402000000000000000101010100000000000000000000000000000000⟩
def a128 : Packed := ⟨(1372,-82),.south,0x3090b0a01060500000003090b090f05050d000102070a090f13130d0000010407070c11100b0400000104060a0d0d09030000000102060b0c08030000000000010408070300000000000001040402000000000000000101010100000000000000000000000000000000⟩
def a192 : Packed := ⟨(1372,-78),.north,0x3090b0a01060500000003090b090f05050d000102070a090f13130d0001020508070c11100b0400010406060a0d0d09030000010406090c0c08030000000102050a0c080300000000000104080703000000000000010404020100000000000001010101000000000000⟩
def a240 : Packed := ⟨(1368,-78),.south,0x40b0d0c020605000000030a0e0c1207050d000103090b0a1115140d000102070a080d13130c0400010407070a0e0e0a040000010406090c0c08030000000102050a0c080300000000000104080703000000000000010404020100000000000001010101000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a240 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a240 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a240 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLRLRLL.blank_if_entry
