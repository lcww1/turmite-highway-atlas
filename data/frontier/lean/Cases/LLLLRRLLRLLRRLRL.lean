import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLLRLLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨5,277,6,8⟩,0xf3efbefff78c,⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.right,.right,.left,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 127787294
def period : Nat := 138

def a0 : Packed := ⟨(7,277),.north,0x40401010000040c0a050000040b04030000040a010c070001080e040f0001020a0200000001050000⟩
def a64 : Packed := ⟨(9,283),.north,0x1010101000001070702010002070e0c060002060d08050001070d040e0701020a11050f0001050d0200000003070000⟩
def a128 : Packed := ⟨(5,279),.south,0x40401010000040c0a050300040b14130900040a110c070001080e040f0801020a11050f0001050d0200000003070000⟩
def a138 : Packed := ⟨(8,278),.north,0x40401010000040c0a050300040b14130900040a110c070001080e040f0801020a1207100001050f0400000004080000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a138 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a138 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a138 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLLRLLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLRLLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLLRLLRRLRL.blank_if_entry
