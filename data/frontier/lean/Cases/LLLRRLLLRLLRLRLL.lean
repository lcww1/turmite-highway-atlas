import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨699,-845,8,9⟩,0x181e7efefefefffefc,⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 5340344358
def period : Nat := 240

def a0 : Packed := ⟨(699,-843),.south,0x10000000000000103080400000001050a0f0a0000000105000a08000000010803040d000000030c0f090400000003050503000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(705,-841),.north,0x10000000000000103080400000001050a0f0a0000000307000a08000002070c04050d0000030b12100a05000001080c0803010100010103030000000000000000000000⟩
def a128 : Packed := ⟨(705,-845),.south,0x10000000000000103080400000001050a100b0000000307000c0a000003090e06070e0000030e17150d050000030e110b06020100040605030101000000000000000000⟩
def a192 : Packed := ⟨(701,-841),.north,0x10000000000000103080400000001050a100b0001010307000c0a0001050a0e06070e0001050f17160e0500010812120c060201030c0f09030101000305050300000000⟩
def a240 : Packed := ⟨(701,-845),.south,0x10200000000000002050a0500000001060d130c0001010308040f0a0001050a0f0a0b0f000105101a180f0600010813140d060201030c0f09040201000305050300000000⟩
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
end TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLLRLLRLRLL.blank_if_entry
