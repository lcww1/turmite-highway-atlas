import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRRRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1306,216,10,8⟩,0x3f9feffbfffffffffbfc,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.right,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 11122817790
def period : Nat := 316

def a0 : Packed := ⟨(1307,223),.south,0x2040a0f0c0b0c00000002060a0908090f00000003080606080b0100000003030205090c0c0a00000000000307090604000000000000030302020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1311,223),.north,0x2060c0f0c0c0d00000103090e0a080a1000000105090808080c02000001050404070a0e0d0a000101010205090b0704000000000102050503020000000000010101010000000000000000000000⟩
def a128 : Packed := ⟨(1311,219),.north,0x2060d100d0d0d00000103090e0b0a0c1100000105090808090f04000001050405080b11110c0001010104090c0c0a07000000000307090604030000000000030302020000000000000000000000⟩
def a192 : Packed := ⟨(1311,221),.north,0x3070e110e0e0d000002040a0f0c0c0d11000002060908080a1004000003090706080c12110c00030404060a0e0d0a070000000105090b0704030000000102050503020000000000010101010000⟩
def a256 : Packed := ⟨(1309,219),.north,0x3070e110e0e0d000002060d100d0d0d11000103090e0b0a0c11040001050a0908090f14110c01050505070b10100c0701010102050a0c0906030000000102050503020000000000010101010000⟩
def a316 : Packed := ⟨(1309,221),.south,0x3070e110e0e0d000003070e110e0e0d110002040a0f0c0b0c11040002060a0908090f14110c03080606080b11110c0703030205090c0c0a07030000000307090604030000000000030302020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a316 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a316 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a316 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRRRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRRLLRL.blank_if_entry
