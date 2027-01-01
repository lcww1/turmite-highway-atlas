import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1419,-561,7,6⟩,0x1fffffdfbf,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 10288985845
def period : Nat := 94

def a0 : Packed := ⟨(-1413,-558),.west,0x100000d0d0a04010008080809040100020404040401000001010101010000000000000000⟩
def a64 : Packed := ⟨(-1415,-560),.west,0x201010e0e0c0704010909090d0a0401020405080904010002030404040100010101010101⟩
def a94 : Packed := ⟨(-1414,-559),.west,0x2010211100c0704010c100d0d0a0401040808080904010002040404040100010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a94 30 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a94 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a94 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRRLRLLRR.blank_if_entry
