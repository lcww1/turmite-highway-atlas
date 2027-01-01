import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLLRRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1881,-1702,10,11⟩,0x3fcffbfeffbffffffeff3fef79cc,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 40624295497
def period : Nat := 364

def a0 : Packed := ⟨(1887,-1702),.east,0x101010101010100000001040303030304000000010307050506050700000103060c0c09070800000103060e04000c0000000103070b020800000000020607090f070a000000020600090d0106000000010400000a0b0000⟩
def a64 : Packed := ⟨(1883,-1702),.west,0x101020202020100000001050404040405000000020407060607070800000204070d0d0b090900000204070f05020d0000020404070c0409000000020507070a10070a0000010407000a0e0106000001020500000b0b0000⟩
def a128 : Packed := ⟨(1887,-1694),.west,0x101000000000000000001040202020202010000010307050505040500000103050b0b08070708000103050c120f0c090900010306091007030d0000020505070c050a000000020507070a10080b0000010407000a0e0207000001020500000b0c0000⟩
def a192 : Packed := ⟨(1889,-1696),.east,0x101010101010101000001040303030304020000010307050506050500000104060c0c09070708000204060e14100c0909020404070b1208030d0002050707090d050a000001040709080a10080b0001020508000a0e0207000001020500000b0c0000⟩
def a256 : Packed := ⟨(1885,-1700),.west,0x101020202020101000001050404040407040000020407060607080700000204070d0d0b080708000204070f15120d0909020404070d1509030d00020507080c0f050a00000104080b0a0a10080b000102080b000a0e0207000001040700000b0c0000⟩
def a320 : Packed := ⟨(1889,-1692),.west,0x100000000000000000001030202020202010100010307050505040704000103050b0b08070807000103050c120f0c080708010306091017130d0909020505070e170a030d00020507080d11060a00000104080b0a0b10080b000102080b000a0e0207000001040700000b0c0000⟩
def a364 : Packed := ⟨(1889,-1700),.east,0x101010101010101000001040303030304020100010307050506050704000103060c0c09070807000103060e14100c0807080103070b1218130d0909020607090f170a030d00020609090d11060a00000104090b0a0b10080b000102080b000a0e0207000001040700000b0c0000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a364 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a364 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a364 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLLRRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLLRRRLLLL.blank_if_entry
