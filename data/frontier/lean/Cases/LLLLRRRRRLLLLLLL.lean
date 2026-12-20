import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRRRLLLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨336,-194,10,10⟩,0x180f0783f1fdfeff3f8fe3f0,⟨[.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.left,.left,.left,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 224496560
def period : Nat := 300

def a0 : Packed := ⟨(336,-186),.south,0x804000000000000000701090c0000000000060b030b0000000000050a0e01080400000004090e0f000d07000002080d0f0e0a0600000002080b0b09050000000002020404020000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(344,-192),.north,0x9050000000000000008020a0d0000000000070c030b0000000000060b0e010804000000050a0e0f000d07000103090e0f0e0a06000001060c0e0d09050000000107080808040000000002020202020200000000000000000000000000⟩
def a128 : Packed := ⟨(338,-188),.north,0x9050000000000000008030b0d0000000000070e060c0000000000060b10080e05000000050a0e11081408000204090e0f100d07000002080d0f0e0a060000000208090909050000000002020202020200000000000000000000000000⟩
def a192 : Packed := ⟨(344,-192),.south,0x9050000000000000009050c0d00000000000811090d0000000000070c120a0e05000000060b0e110814080002050a0e0f100d07000204090e0f0e0a06000002070c0a0909050000000208080402020200000002020202000000000000⟩
def a256 : Packed := ⟨(340,-188),.north,0x9050000000000000009050c0d00000000000811090d0000000000070c120a0e05000000060b0f150c15080002050a0e0f141208000204090e0f0e0b07000002080d0f0e0a0600000002080b0b09050200000002020404020200000000⟩
def a300 : Packed := ⟨(338,-188),.south,0x9050000000000000009050c0d000000000008140c0d00000000000711190c0e05000000060b131b0e15080002050a0e11181408000204090e0f100d07000002080d0f0e0a0600000002080b0b09050200000002020404020200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a300 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a300 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a300 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRRRLLLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRRLLLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRRRLLLLLLL.blank_if_entry
