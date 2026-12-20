import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLRRLRRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨312,410,9,10⟩,0x3ffffff7fffffcfe7f3fc60,⟨[.left,.right,.left,.right,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 140428738
def period : Nat := 228

def a0 : Packed := ⟨(313,411),.north,0x1020200000000000104070806000000010404070d0a00000104040306000000000104030509000000000002060909000000000002080c080900000001030000000000⟩
def a64 : Packed := ⟨(315,417),.north,0x10100000000000001040401000000000103030404020200000102020508080806000000040806080d0a00000105060406000000000105040509000000000003070a0a000000000002090d090a00000001030000000000⟩
def a128 : Packed := ⟨(313,419),.north,0x1020201000000000104070705020000010303060c0a040000010202050d0f0b070000000408080b0f0b00000105060406000000000105040509000000000003070a0a000000000002090d090a00000001030000000000⟩
def a192 : Packed := ⟨(319,415),.north,0x1020202020100000104070806030100010404070d0a040001030303060d0f0b070102010509080b0f0b00010408080506000000010609050609000001030305080a0a0000010201030a0d090a00000002040000000000⟩
def a228 : Packed := ⟨(315,413),.north,0x1020202020100000104070806030100010404070d0a040001040403060d0f0b070104030509080b0f0b0002060909080800000002080c08090b0000010304070a0b0a0000010201030a0d090a00000002040000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLRRLRRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LRLRLLRRLRRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLRRLRRLLRLL.blank_if_entry
