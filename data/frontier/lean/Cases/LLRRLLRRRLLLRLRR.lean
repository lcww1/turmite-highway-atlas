import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLRRRLLLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨126,-534,6,7⟩,0x2dbeffffff,⟨[.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.right,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 720738273
def period : Nat := 70

def a0 : Packed := ⟨(127,-528),.east,0x800000100060d00000103090d00000103080705000104030304000101010101000000000000⟩
def a64 : Packed := ⟨(127,-530),.west,0x900010200070e000104060c0e000103090d0806010308070505010403030402010101010101⟩
def a70 : Packed := ⟨(128,-529),.east,0x9000102000810000104060d10000103090d0806010308070505010403030402010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a70 6 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a70 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a70 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLRRRLLLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRRLLLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLRRRLLLRLRR.blank_if_entry
