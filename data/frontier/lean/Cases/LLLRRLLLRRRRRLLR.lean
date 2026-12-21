import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-555,339,8,8⟩,0x3f3f3f3f3f7ffe8c,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 1909363495
def period : Nat := 126

def a0 : Packed := ⟨(-548,339),.east,0x1010101010000000504040501000000070b0d06020000000d040f060200000008030b050100020c060e080301000e00000005020000⟩
def a64 : Packed := ⟨(-554,343),.west,0x1020202020000000605080a02000000080c110c030000000f061109030000020b050d070200030e070f0a0502000f00000006030000⟩
def a126 : Packed := ⟨(-549,340),.east,0x101010101010000020504040501000006070b0d06020000090d140f060200001008130b050100020c060e080301030e080f0a0502000f00000006030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a126 62 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a126 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a126 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRRRRRLLR.blank_if_entry
