import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLRRLLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-290,-384,9,10⟩,0x1f8ffff7fbffffffffff9fc,⟨[.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 283116456
def period : Nat := 320

def a0 : Packed := ⟨(-290,-376),.south,0x60b0a0a00000000040a07060c0f03000004060402070e00000000010504070e000000000003090d0b0a00000000040a0d0801000000000405060803000000000000000303000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-284,-382),.north,0x60b0a0a00000000040a07060c1004000004060402080f00000000010606090f0000000000050b0e0c0a00000000060c0d0801000000040a07060803000002070803000303000003030303000000000000000000000000⟩
def a128 : Packed := ⟨(-288,-378),.south,0x60b0a0a00000000040a07060c10040000040604040b10000000000107090c100000000000060c0f100d00000303070d0e0c04000003080c0a080803000003080a06010303000003030404000000000000000000000000⟩
def a192 : Packed := ⟨(-284,-378),.north,0x303070c0a0a00000003080c09070c10040003080a09060b1000000304060c0b0d100000000202070d0f100d00000303070d0e0c04000003080c0a080803000003080a06010303000003030404000000000000000000000000⟩
def a256 : Packed := ⟨(-288,-384),.south,0x404070c0a0a000000050a0c09070c100400060b0a09060b1000040a07060c0b0d100004060402070d0f100d00010504070d0e0c04000003090d0a0808030000040a0c07010303000004050507030000000000000002020000⟩
def a320 : Packed := ⟨(-288,-378),.south,0x404070c0b0b000000050a0c0a090d100400060b0a0a0b0f1000040a07060c0f13120004060402070e12140f00010504070e101007000003090d0b0a0b050000040a0d08010404000004050608030000000000000003030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a320 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a320 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLRRLLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRLLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRLLLLLLR.blank_if_entry
