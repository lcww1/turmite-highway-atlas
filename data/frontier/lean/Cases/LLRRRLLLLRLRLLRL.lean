import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1170,2562,10,8⟩,0x3fcfffffffffbf87c1e0,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 58454210140
def period : Nat := 268

def a0 : Packed := ⟨(-1164,2562),.north,0x101010101010000000103050505040100000104080b0a0704010000080d01030f0502000000000409060b03000000000009090d030000000000⟩
def a64 : Packed := ⟨(-1166,2566),.south,0x101020201010000000102040606040100000103070908070401000104090d0e0a04020100080d0204110702000000000409070c03000000000009090e040000000000⟩
def a128 : Packed := ⟨(-1166,2566),.north,0x101020201010000000103070806040100000104090d0d0904010001040a10141107020100080d0307170c0300000000040a090e04000000000009090f050000000000⟩
def a192 : Packed := ⟨(-1168,2566),.north,0x101010101010000000103050505040100000104080b0a0704010001040a0e120e04020101040a1016150a030100080d0307180d0300000000040a090e04000000000009090f050000000000⟩
def a256 : Packed := ⟨(-1162,2564),.north,0x101010101010000000103050505040102020104080b0a0704010307080d11130f050201030a0f1419160b03010009100608180d0300000000070d090e0400000000000a0a0f050000000000⟩
def a268 : Packed := ⟨(-1166,2564),.north,0x101010101010000000103050505040102020104080b0a0704010307080d11130f050201030a0f1419160b03010009120809190d0300000000080f0a0f0500000000000a0a0f050000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a268 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a268 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a268 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLLRLRLLRL.blank_if_entry
